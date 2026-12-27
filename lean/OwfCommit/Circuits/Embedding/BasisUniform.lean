import OwfCommit.Circuits.Embedding.BasisLayout
import OwfCommit.Circuits.Wiring.LayoutMap
import OwfCommit.Simulation.VerifierInput.Block
import OwfCommit.Circuits.Arithmetic.Native

/-!
# Uniform generation of the fixed gate array

Only the three sizes are supplied to the layout generator. Decode the
reversible computation to recover its width and commands, route its wires
past the data register, and route the selectors around the read-only input
and work registers. Reuse the same computation to erase the bank.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number fit size)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmPair (pair bounded head tail)
open WordAlgorithmSub (minus)
open WordAlgorithmSum (numEq)
open WordAlgorithmList (concatenate)
open VerifierInputList (Commands)
open VerifierInputBlock (Fields typed)
open GateStream (Block rawStep decode_encode)
open ReversibleOWF (qubits compileAtWidth)
open GateStreamCodeLayer (sizeOfBank layer)
open CircuitWiringLayoutMap (Located stop skip use emit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem uniform {X : Type} {r q m t : X → ℕ} {u : X → Message}
    (M : Machine) (h : Fits r u) (Q : Computes r u (digits q))
    (I : Computes r u (digits m)) (T : Computes r u (digits t)) :
    Computes r u (digits fun x => width M (q x) (m x) (t x)) ∧
    Commands r u (fun x => (fixed M (q x) (m x) (t x)).map rawStep) := by
  let k (x : X) := sizeOfBank (q x) (t x)
  have K : Computes r u (digits k) := GateStreamCodeLayer.extent h Q T
  let block (x : X) : Block :=
    ⟨qubits M (m x) (k x),compileAtWidth M (m x) (k x),[],[]⟩
  have native : Fields r u block :=
    typed h (GateArithmeticNative.generate h I K M) (fun _ => decode_encode _)
  have N : Computes r u (digits fun x => qubits M (m x) (k x)) := native.qubits
  have W : Computes r u (digits fun x => work M (m x)) := by
    apply numEq (minus h (minus h (minus h N (number h 1)) K) I)
    intro x
    change m x + work M (m x) + k x + 1 - 1 - k x - m x = work M (m x)
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
  have two := number h 2
  have total : Computes r u (digits fun x => width M (q x) (m x) (t x)) :=
    plus h Q (plus h I (plus h (plus h W K) two))
  have first : Commands r u (fun x => (compute M (q x) (m x) (t x)).map rawStep) := by
    have route : Located r u (fun x => computeMap M (q x) (m x) (t x)) :=
      skip Q (use N stop)
    exact emit (fun x => compute_width M (q x) (m x) (t x))
      (fun x => compute_span M (q x) (m x) (t x))
      (fun x => compileAtWidth M (m x) (k x)) h N total route native.forward
  have middle : Commands r u (fun x => (execute M (q x) (m x) (t x)).map rawStep) := by
    have route : Located r u (fun x => switchMap M (q x) (m x) (t x)) :=
      use Q (skip (plus h I W) (use (plus h K two) stop))
    exact emit (fun x => switch_width M (q x) (m x) (t x))
      (fun x => switch_span M (q x) (m x) (t x))
      (fun x => layer (q x) (t x)) h (plus h (plus h Q K) two) total route
      (GateStreamCodeLayer.emit h Q T)
  refine ⟨total,?_⟩
  simp only [fixed,List.map_append]
  exact concatenate h (concatenate h first middle) first

/-- Bounding the three parameters alone suffices to bound the generated
width and the entire gate count. For this estimate the generator can be
given the three unary sizes directly. -/
theorem fixed_poly {X : Type} {r q m t : X → ℕ} (M : Machine)
    (Q : Poly r q) (I : Poly r m) (T : Poly r t) :
    Poly r (fun x => width M (q x) (m x) (t x)) ∧
    Poly r (fun x => (fixed M (q x) (m x) (t x)).length) := by
  have v : Fits r (pair m (digits t)) := bounded I (fit.mpr T)
  have h := bounded Q v
  obtain ⟨W,L⟩ := uniform M h (head h) ((tail h).seq (head v)) ((tail h).seq (tail v))
  exact ⟨size h W,size h (numEq (WordAlgorithmSequence.count h L) (fun _ => List.length_map _))⟩

end
end OwfCommit.CircuitBasis
