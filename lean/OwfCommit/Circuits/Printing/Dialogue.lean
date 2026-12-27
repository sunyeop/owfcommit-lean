import OwfCommit.Circuits.Printing.PortWriter
import OwfCommit.Circuits.Printing.Correspond
import OwfCommit.Circuits.Printing.Extract

/-!
# Adaptive instruments and length-uniform circuits

Both descriptions fix a public request and a private register width. An
adaptive program can measure and branch during the computation. A
length-uniform circuit uses a fixed gate list, a final measurement and a
uniform classical reader. Their common semantics specify what happens when a
continuation receives the reported outcome and the remaining state.
-/
namespace OwfCommit.PrintedCircuit.Static.Dialogue

open ClassicalInteraction
open CircuitDefer (Program Valid)
open FreshAncilla (action Generated generated_iff Simple)
open CircuitContinuation (After follow)
open UniformTuringMachine (Polynomial)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Fits)
open CircuitFeedforward (poly_iff)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 2900

variable {X : Type}

/--
An operation indexed by the request, reference dimension and continuation.
The realization predicates below test continuations that send zero to zero
on every report.
-/
abbrev Law (q : X → ℕ) :=
  ∀ x, ∀ t, After (2^q x) t → JointOperator (2^q x) t → JointOperator (2^q x) t

variable (r : X → ℕ) (u : X → Message) {q : X → ℕ} (T : Law q)

/--
A uniformly generated program with temporary qubits, measurement records
and a classical output function realizes the prescribed operation.
-/
def Adaptive : Prop :=
  ∃ (w s : X → ℕ) (A : ∀ x, Program (q x+w x) (s x)) (valid : ∀ x, Valid (A x))
    (out : ∀ x, Bits (w x+s x) → Message), Generated r u A out ∧
      ∀ x t (K : After (2^q x) t), (∀ y, K y 0 = 0) → ∀ ρ,
        follow (action (A x) (valid x) (decodeReport ∘ out x)) K ρ = T x t K ρ

/--
One uniform circuit family realizes the operation. The request arrives on
basis wires, and a polynomial-time reader decodes the measured suffix.
-/
def Fixed : Prop :=
  ∃ (F : Family) (le : ∀ x, q x ≤ F.data (u x).length)
    (out : ∀ x, Bits (F.extra (u x).length (q x)) → Message),
    F.Uniform ∧ Readable F r u q out ∧
      ∀ x t (K : After (2^q x) t), (∀ y, K y 0 = 0) → ∀ ρ,
        F.followAll (u x) (le x) (out x) K ρ = T x t K ρ

variable {r u T}

theorem forward (I : Framed r u) (P : Polynomial r u (digits q))
    (H : Adaptive r u T) : Fixed r u T := by
  obtain ⟨w,s,A,ok,out,g,d⟩ := H
  obtain ⟨U,O⟩ := (generated_iff I.fits).mp g
  obtain ⟨W,F,h,a,e,_⟩ := I.print U
  have R := I.observer ((poly_iff I.fits).mp P) U O h.uniform e
  refine ⟨F,fun x => F.reduced (grouping _ _ _) (e x),_,h.uniform,R,?_⟩
  intro x t K z ρ
  exact (h.correspond (a x) (e x) (ok x) (out x) K z ρ).trans (d x t K z ρ)

theorem backward (I : Fits r u) (P : Polynomial r u (digits q))
    (H : Fixed r u T) : Adaptive r u T := by
  obtain ⟨F,le,out,h,O,d⟩ := H
  obtain ⟨w,U,g⟩ := simple le out h I ((poly_iff I).mp P)
  let m (x : X) := F.extra (u x).length (q x)
  let S (x : X) : Simple (q x) := ⟨m x,w x,out x⟩
  refine ⟨m,fun _ => 0,fun x => (S x).body,fun x => (S x).valid,out,
    ⟨(CircuitFeedforward.encode_iff I).mpr U,O⟩,?_⟩
  intro x t K z ρ
  exact (g x K ρ).symm.trans (d x t K z ρ)

/--
For a framed request and a computable private width, adaptive and fixed
circuits realize the same operations on all joint inputs.
-/
theorem exact_iff (I : Framed r u) (P : Polynomial r u (digits q)) (T : Law q) :
    Adaptive r u T ↔ Fixed r u T := ⟨forward I P,backward I.fits P⟩

/--
Adding a unary size field yields the same characterization for requests
whose encoded length is polynomially bounded by that size.
-/
theorem framed_iff (I : Fits r u) (P : Polynomial r (frame r u) (digits q)) (T : Law q) :
    Adaptive r (frame r u) T ↔ Fixed r (frame r u) T := exact_iff (framed I) P T

end
end OwfCommit.PrintedCircuit.Static.Dialogue
