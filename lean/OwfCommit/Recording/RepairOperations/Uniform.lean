import OwfCommit.Recording.RepairOperations.Build
import OwfCommit.Arguments.Initialization.Access
import OwfCommit.Hashing.IndexedCircuit.Rows
import OwfCommit.Simulation.RoundInput.Binary

/-! Generate the source draw words and recover their classical control
data on any history, including partially populated records. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open ProverInitializationTape (Tape)
open ProverInitializationScript (History readout)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open PermutationIndexDivide (value value_vector)
open WordAlgorithmSum (numEq)
open FiniteGateSet (basis)
open RoundSchedulePlan (pad)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k c T : X → ℕ} {u : X → Word}
  {h : ∀ x, History (k x)} {Y : X → Type}

theorem uniform_draw (label : ∀ x, Bits (c x) ≃ Y x)
    (input : Fits r u) (P : Computes r u (digits p))
    (C : Computes r u (digits c)) (H : Tape r u h) :
    Commands r u (fun x => gatesOf ((coins (p x) (k x) (label x)).word (h x))) ∧
    Computes r u (fun x => List.ofFn ((label x).symm
      ((coins (p x) (k x) (label x)).output (h x)))) := by
  refine ⟨(ProverInitializationAccess.tape input P C H).gates,?_⟩
  apply (H.read input C).output
  intro x
  simp only [readout,coins,MeasuredProgramLocal.action,Equiv.symm_apply_apply]

private theorem rank_read {m n : ℕ} (eq : 2^m = n) (b : Bits m) :
    value (List.ofFn b) = (route eq b).val := by
  rw [value_vector,← NPFastBinary.binary_eq]
  rfl

theorem uniform_rank (eq : ∀ x, 2^(c x) = T x) (b : ∀ x, Bits (c x))
    (input : Fits r u) (N : Computes r u (digits T))
    (B : Computes r u (fun x => List.ofFn (b x))) :
    Computes r u (digits fun x => (route (eq x) (b x)).val) := by
  have low : WordAlgorithmGrowth.Poly r (fun x => value (List.ofFn (b x))) := by
    apply (size input N).mono
    intro x
    rw [rank_read (eq x)]
    exact (route (eq x) (b x)).isLt.le
  exact numEq (RoundInputCodeBinary.decode input B low) (fun x => rank_read (eq x) _)

theorem uniform_position (eq : ∀ x, 2^(c x) = T x)
    (input : Fits r u) (P : Computes r u (digits p))
    (C : Computes r u (digits c)) (N : Computes r u (digits T)) (H : Tape r u h) :
    Computes r u (digits fun x =>
      ((coins (p x) (k x) (route (eq x))).output (h x)).val) := by
  let f := fun x => route (eq x)
  let b := fun x => (f x).symm ((coins (p x) (k x) (f x)).output (h x))
  apply numEq (uniform_rank eq b input N (uniform_draw f input P C H).2)
  intro x
  simp only [b,f,Equiv.apply_symm_apply]

theorem uniform_slot {m : X → ℕ} (eq : ∀ x, 2^(c x) = m x)
    (i : ∀ x, Fin (T x))
    (input : Fits r u) (P : Computes r u (digits p))
    (C : Computes r u (digits c)) (N : Computes r u (digits T))
    (M : Computes r u (digits m)) (I : Computes r u (digits fun x => (i x).val))
    (H : Tape r u h) :
    Computes r u (digits fun x =>
      ((coins (p x) (k x) (tapeRoute (T x) (eq x))).output (h x) (i x)).val) := by
  let f := fun x => tapeRoute (T x) (eq x)
  let b := fun x => (f x).symm ((coins (p x) (k x) (f x)).output (h x))
  have bytes := (uniform_draw f input P (times input N C) H).2
  let row := fun x => NativeTargetHash.pack.symm (b x) (i x)
  apply numEq (uniform_rank eq row input M
    (IndexedHashCircuitRows.nth (v := b) (i := i) input bytes I C))
  intro x
  have hx : route (eq x) (row x) = f x (b x) (i x) := rfl
  rw [hx]
  simp only [b,f,Equiv.apply_symm_apply]

theorem uniform_time {m l g : X → ℕ} (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))
    (input : Fits r u) (N : Computes r u (digits T))
    (E : Computes r u (digits fun x => (A x).estimateTime))
    (R : Computes r u (digits fun x => (A x).operationTime)) :
    Computes r u (digits fun x => (A x).script.time) :=
  plus input (number input 1) (plus input (number input 1)
    (plus input (times input N (plus input E (plus input (number input 1) R))) E))

end
end OwfCommit.RepairOperation
