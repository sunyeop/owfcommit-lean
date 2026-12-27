import OwfCommit.Circuits.Printing.Dialogue
import OwfCommit.Circuits.Printing.ParsePort

/-!
# Finite control and adaptive programs

To extract a circuit, execute the bounded loader and observer. Failed loads
and invalid instructions retain their idle behavior. Conversely, construct
finite programs for the classical control and readout together with their
clocks.
-/
namespace OwfCommit.PrintedCircuit.Static.Dialogue

open ClassicalInteraction
open CircuitDefer (Program Valid Uniform Observer Queries)
open CircuitContinuation (After follow)
open FreshAncilla (Simple generated_iff obs_fit compile_uniform)
open CircuitModel (machine Network)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits)
open SharedOpeningProgram (Hardware)
open CircuitFeedforward (poly_iff)
open UniformTuringMachine (Polynomial)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3000

variable {X : Type} (r : X → ℕ) (u : X → Message) {q : X → ℕ} (T : Law q)

/--
One finite program realizes the operation on all requests, all reference
systems and all continuations that preserve zero on each report.
-/
def Stack : Prop :=
  ∃ M : Hardware, ∀ x t (K : After (2^q x) t), (∀ y, K y 0 = 0) → ∀ ρ,
    follow ((machine M).act (r x) (2^q x) (u x)) K ρ = T x t K ρ

variable {r u T}

theorem to_stack (I : Fits r u) (H : Adaptive r u T) : Stack r u T := by
  obtain ⟨w,s,A,ok,out,g,d⟩ := H
  obtain ⟨U,O⟩ := (generated_iff I).mp g
  obtain ⟨M,t⟩ := compile_uniform U I O
  refine ⟨M,?_⟩
  intro x l K z ρ
  have e := FreshAncilla.deferred (A x) (ok x) _ _ _ (out x)
    (t.stack.load x) (t.stack.read x) K z ρ
  exact e.symm.trans (d x l K z ρ)

theorem from_stack (I : Parsed r u) (Q : Computes r u (digits q)) (H : Stack r u T) :
    Adaptive r u T := by
  obtain ⟨M,t⟩ := H
  let S (x : X) := Simple.snapshot M (r x) (q x) (u x)
  have U : Uniform r u (fun x => (S x).body) :=
    Simple.uniform (C := S) I.fits Q
      (Simple.snapshot_space M I.fits I.clock Q (identity _ _))
      (Simple.snapshot_steps M I.fits I.clock Q (identity _ _))
  let m (x : X) := (S x).work + 0
  have b : WordAlgorithmGrowth.Poly r m :=
    WordAlgorithmJoin.size I.fits (Simple.snapshot_space M I.fits I.clock Q (identity _ _))
  have a := I.read m b
  let j (i : Queries m) := i.1
  have O : Observer r u (fun x => (S x).answer) :=
    Simple.snapshot_answer M (appended_fit I.fits b)
      (a.seq (I.clock.restrict j)) (a.seq (Q.restrict j)) a
      (h := fun i => i.2) (I.suffix b)
  refine ⟨fun x => (S x).work,fun _ => 0,fun x => (S x).body,
    fun x => (S x).valid,fun x => (S x).answer,(generated_iff I.fits).mpr ⟨U,O⟩,?_⟩
  intro x l K z ρ
  exact (Simple.run_snapshot M (r x) (q x) (u x) K z ρ).trans (t x l K z ρ)

/--
On a parsed request with a polynomial-time private width, the finite
program and adaptive instrument descriptions are equivalent.
-/
theorem adaptive_iff (I : Parsed r u) (Q : Polynomial r u (digits q)) (T : Law q) :
    Stack r u T ↔ Adaptive r u T :=
  ⟨from_stack I ((poly_iff I.fits).mp Q),to_stack I.fits⟩

/--
For framed requests, a finite program and a single circuit per input
length realize exactly the same operations.
-/
theorem stack_iff (I : Fits r u) (Q : Polynomial r (frame r u) (digits q)) (T : Law q) :
    Stack r (frame r u) T ↔ Fixed r (frame r u) T :=
  (adaptive_iff (parsed_frame I) Q T).trans (framed_iff I Q T)

end
end OwfCommit.PrintedCircuit.Static.Dialogue
