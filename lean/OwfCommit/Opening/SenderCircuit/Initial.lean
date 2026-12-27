import OwfCommit.Opening.SenderCircuit.Plan

/-! The source plan starts in basis state zero. Every environment slice
therefore has the same column as the registered scalar preparation. -/
namespace OwfCommit.SenderCircuitInitial

open ClassicalInteraction Matrix
open MeasuredProgramPlan (eval)
open SenderCircuitPlan (initial)
open SenderMachine (Program memory source interpreter initializeSource)
open CoherentSimulationPad (slice)
open SharedOpeningProgram (SourceWord)
open MeasuredGateError (kraus)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

abbrev column (s : SourceWord) (i : Fin (2^s.word.env)) :=
  kraus (2^s.memoryBits) (2^s.word.env) (initializeSource s).targetColumns i

theorem entry (s : SourceWord) (i : Fin (2^s.word.env)) (a : Fin (2^s.memoryBits)) :
    column s i a 0 = slice s.word i a 0 := by
  unfold column GateOpening.Initialized.targetColumns
  rw [SenderMachine.initializeSource_target]
  simp only [slice,kraus,SharedOpening.Word.columns,MeasuredGateError.initialized,
    Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

private theorem expectation {d : ℕ} [NeZero d] (M E : Operator d)
    (L : Matrix (Fin d) (Fin 1) ℂ) (h : ∀ a, L a 0 = M a 0) :
    (Mᴴ * E * M) 0 0 = Matrix.trace (E * (L * Lᴴ)) := by
  rw [← Matrix.mul_assoc E,Matrix.trace_mul_cycle]
  simp only [Matrix.trace,Fintype.sum_unique,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,show (default : Fin 1) = 0 from rfl,h]

theorem one (s : SourceWord) (i : Fin (2^s.word.env)) (E : Operator (2^s.memoryBits)) :
    ((slice s.word i)ᴴ * E * slice s.word i) 0 0 =
      Matrix.trace (E * (column s i * (column s i)ᴴ)) :=
  expectation (slice s.word i) E (column s i) (entry s i)

variable (P : BitProtocol) (A : Program) (n k : ℕ)

abbrev state : Operator (memory A n) := (interpreter.circuit P A n).initial.density

theorem density :
    state P A n =
      ∑ i, column (source A n) i * (column (source A n) i)ᴴ := by
  let s := source A n
  change (∑ i, column s i * (1 : Operator 1) * (column s i)ᴴ) = _
  simp only [Matrix.mul_one,s]

theorem trace_eq (E : Operator (memory A n)) :
    (eval (initial A n k) 1 [] (fun _ => E)) 0 0 =
      Matrix.trace (E * state P A n) := by
  rw [density,Matrix.mul_sum,Matrix.trace_sum]
  let W := (source A n).word
  change (∑ i, (slice W i)ᴴ * E * slice W i) 0 0 = _
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => one (source A n) i E)

theorem law (E : Operator (memory A n)) :
    ((eval (initial A n k) 1 [] (fun _ => E)) 0 0).re =
      (Matrix.trace (E * state P A n)).re :=
  congrArg Complex.re (trace_eq P A n k E)

end
end OwfCommit.SenderCircuitInitial
