import OwfCommit.Circuits.Uniform.CanonicalLayout
import OwfCommit.Circuits.Interactions.ExchangeBits
import OwfCommit.Circuits.GateLists.RoutingUniform

/-!
# Register identities and uniform generation of both exchanges

The exposed bits can be in any order relative to the two original
fields. The generator only computes offsets, lengths and lists of gates.
-/
namespace OwfCommit.CanonicalCircuit

open CircuitExchange (act shift)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus)
open GateStream (rawStep)
open WordAlgorithmList (concatenate)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {p q d n : ℕ}

theorem move_input {a b : ℕ} (left : a+d ≤ b) (right : b+d ≤ p) (x : Bits d) :
    act p a b d left right (load p a x) = load p b x := by
  funext j
  rcases CircuitExchange.classify p a b d left right j with ⟨i,rfl⟩|⟨i,rfl⟩|⟨h,k⟩
  · refine (CircuitExchange.first p a b d left right _ i).trans ?_
    rw [load_zero a _ _ (by dsimp; omega),
      load_zero b _ _ (by simp only [CircuitExchange.lo]; omega)]
  · refine (CircuitExchange.second p a b d left right _ i).trans ?_
    exact (load_bit a (by omega) x i).trans (load_bit b right x i).symm
  · rw [CircuitExchange.outside p a b d left right _ _ h k,load_zero _ _ _ h,load_zero _ _ _ k]

namespace Layout

variable (L : Layout q p d n)

theorem pre_eq (x : Bits d) : L.pre (load p L.src x) = scatter L.wires (load q L.input x) :=
  (move_input L.inLow L.inHigh x).trans (L.scatter_load x).symm

theorem dstHigh : L.dst+n ≤ p := L.dstFit.trans ((Nat.le_add_right _ _).trans L.inside)

theorem read_eq :
    field L.dst L.dstHigh ∘ L.post ∘ scatter L.wires = field L.output L.outputFit := by
  funext x j
  refine (CircuitExchange.first p L.dst (L.k+L.output) n L.outLow L.outHigh
    (scatter L.wires x) j).trans ?_
  let t : Fin q := ⟨L.output+j.val,by have := L.outputFit; omega⟩
  have a : (⟨L.k+L.output+j.val,by have := L.outHigh; omega⟩ : Fin p) = L.wires t := by
    apply Fin.ext
    simp only [wires_val,t,Nat.add_assoc]
  rw [a,scatter_bit]
  rfl

variable {X : Type} {p q d n r : X → ℕ} {u : X → Message}
  (L : ∀ x, Layout (q x) (p x) (d x) (n x)) {w : ∀ x, Steps (q x)}

theorem uniform (F : Fits r u)
    (P : Computes r u (digits p)) (Q : Computes r u (digits q))
    (D : Computes r u (digits d)) (N : Computes r u (digits n))
    (K : Computes r u (digits fun x => (L x).k))
    (S : Computes r u (digits fun x => (L x).src))
    (T : Computes r u (digits fun x => (L x).dst))
    (I : Computes r u (digits fun x => (L x).input))
    (O : Computes r u (digits fun x => (L x).output))
    (W : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => ((L x).circuit (w x)).map rawStep) := by
  have a := CircuitExchange.uniform F P S (plus F K I) D
    (fun x => (L x).inLow) (fun x => (L x).inHigh)
  have b := CircuitExchange.shift_uniform F P K Q W (fun x => (L x).inside)
  have c := CircuitExchange.uniform F P T (plus F K O) N
    (fun x => (L x).outLow) (fun x => (L x).outHigh)
  simp only [circuit,List.map_append]
  exact concatenate F (concatenate F a b) c

end Layout
end OwfCommit.CanonicalCircuit
