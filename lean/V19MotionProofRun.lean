import V19MotionProofStep

/-! Stop before the selected cycle, preserving the entire adaptive
instrument on every supported input and allowing log-dependent tests. -/
namespace OwfCommit.V19MotionProof

open Matrix ClassicalInteraction V19HeavyHistoryWorkspace V19RetainedWorkspace
open SourceStopExecution SourceStopExecution.Recorder V19SourceInstrument
open V19FlowProofPlan V19ResponderProofLocal
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19SourceInstrument.cycle OwfCommit.V19SourceInstrument.runAt
  OwfCommit.V19SourceInstrument.raw OwfCommit.V19SourceInstrument.continues
  OwfCommit.V19SourceInstrument.prepend OwfCommit.V19SourceInstrument.terminal
  OwfCommit.V19SourceInstrument.blank from V19SourceInstrument

variable {X : Type} [Fintype X] {d D k : ℕ} {J : Instrument X d} {W r : ℕ} [NeZero W]
variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  {S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image}
  {I : Instrument (Option (Fin estimates)) d}
  {encode : Operator D →ₗ[ℂ] Operator d} {P : Steps padded estimates seeds D k}
  [Nonempty (Fin seeds)]
local notation "R" => V19RawSource.withoutHeavy (cyclic J W r S I)

omit [NeZero W] [Nonempty (Fin seeds)] in
private theorem dead_run (A : Steps padded estimates seeds D k)
    (n : ℕ) (tape : Fin n → Fin padded) (j : Fin n) (F : Bool → Operator D) :
    eval (A.run false n tape j) (A.time n) [] F = F false := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    rw [Steps.run]
    cases j using Fin.cases <;> simp [Steps.atStop]

theorem Valid.run (H : Valid J S I encode P) (alive : Bool)
    (n : ℕ) (tape : Fin n → Fin padded) (j : Fin n)
    {used : ℕ} (fits : used+n-1 ≤ W)
    (E : (History n padded estimates seeds indices fingerprints × Option (Fin estimates)) → Operator (dim J W r)) (F : Bool → Operator D)
    (h : ∀ y, Restricts J W r (used+n-1) (E y) (encode (F y.2.isSome))) :
    Restricts J W r used
      (ipull (OwfCommit.V19SourceInstrument.runAt R alive n tape j) E)
      (encode (eval (P.run alive n tape j) (P.time n) [] F)) := by
  induction n generalizing alive used F with
  | zero => exact j.elim0
  | succ n ih =>
    rw [OwfCommit.V19SourceInstrument.runAt, Steps.run]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero, Fin.cases_zero, ipull_readout, Steps.atStop,
        OwfCommit.V19SourceInstrument.terminal]
      cases alive with
      | false =>
        simp only [Bool.false_eq_true,ite_false,ipull_pure,eval_constant]
        exact (h (OwfCommit.V19SourceInstrument.blank none)).mono (used := used) (by omega)
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl, show P.time (n+1) = P.estimateTime + (n+1)*P.cost
          from Nat.add_comm _ _, eval_bind, H.estimate _]
        apply restrict_estimate
        intro a
        rw [eval_constant]
        exact (h (OwfCommit.V19SourceInstrument.blank a)).mono (used := used) (by omega)
    | succ j =>
      have live : used < W := by have := j.isLt; omega
      rw [Fin.cases_succ, Fin.cases_succ, ipull_readout, ipull_keep]
      let next := fun o : CycleLabel estimates seeds indices fingerprints =>
        OwfCommit.V19SourceInstrument.continues (OwfCommit.V19SourceInstrument.raw o)
      let test := fun (o : CycleLabel estimates seeds indices fingerprints) (y : History n padded estimates seeds indices fingerprints × Option (Fin estimates)) => E (OwfCommit.V19SourceInstrument.prepend (tape 0) (o,y))
      have tail (o : CycleLabel estimates seeds indices fingerprints) :=
        ih (next o) (Fin.tail tape) j (used := used+1) (by omega) (test o) F
          (fun y => by
            rw [show used+1+n-1 = used+(n+1)-1 from by omega]
            exact h (OwfCommit.V19SourceInstrument.prepend (tape 0) (o,y)))
      cases alive with
      | false =>
        simp only [OwfCommit.V19SourceInstrument.cycle, Bool.false_eq_true, ite_false,
          ipull_pure, eval_constant]
        have h₀ := (tail (none,none)).mono (Nat.le_succ used)
        have dead : eval (P.run (next (none,none)) n (Fin.tail tape) j) (P.time n) [] F =
            F false := by
          exact dead_run P n (Fin.tail tape) j F
        rw [dead] at h₀
        exact h₀
      | true =>
        rw [ite_eq_left rfl, P.time_succ, eval_bind]
        exact H.cycle _ live _ _ tail

variable {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]
theorem Script.correct (A : Script T padded estimates seeds D k)
    (steps : Valid J S I encode A.steps)
    (stop : Draw (Function.Embedding.refl _) A.stop A.stopTime) (tape : Draw (Function.Embedding.refl _) A.tape A.tapeTime)
    {used : ℕ} (fits : used+T-1 ≤ W)
    (E : Label T padded estimates seeds indices fingerprints → Operator (dim J W r))
    (F : Bool → Operator D)
    (h : ∀ y, Restricts J W r (used+T-1) (E y) (encode (F y.2.2.2.isSome))) :
    Restricts J W r used (ipull (V19SourceInstrument.instrument (T := T) R true) E)
      (encode (eval A.plan A.time [] F)) := by
  simp only [V19SourceInstrument.instrument,ipull_keep,ipull_sample,plan,time,eval_bind]
  apply restrict_encoded_draw stop
  intro j
  apply restrict_encoded_draw tape
  intro u
  exact steps.run true T u j fits _ _ (fun y => h (j,u,y))

end
end OwfCommit.V19MotionProof
