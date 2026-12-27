import OwfCommit.Extraction.CandidateCheck.Plan
/-! Expose the first live transition of the counted tape interval. -/

namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open ResponseSamplerLoop (loop)

variable {α : Type} {padded estimates seeds D k : ℕ}
    (A : Scheme α padded estimates seeds D k)

namespace Scheme
theorem eval_walk (tape : ℕ → Fin padded) (n : ℕ) (E : Bool → Operator D) :
    eval (A.walk tape (n+1)) ((n+1)*A.steps.cost) [] E =
      eval (A.steps.step (tape 0)) A.steps.cost [] (fun b =>
        if b then eval (A.walk (fun i => tape (i+1)) n) (n*A.steps.cost) [] E else E false) := by
  induction n generalizing E with
  | zero =>
    simp only [walk,loop,Nat.succ_mul,eval_bind,eval_constant,tick,ite_true]
    apply congrArg (eval _ _ [])
    funext b
    cases b <;> rfl
  | succ n ih =>
    have shift (j : ℕ) (F : Bool → Operator D) (s : ℕ → Fin padded) :
        eval (A.walk s (j+1)) ((j+1)*A.steps.cost) [] F =
          eval (A.walk s j) (j*A.steps.cost) []
            (fun b => eval (A.tick s j b) A.steps.cost [] F) := by
      rw [walk,loop,Nat.succ_mul,eval_bind]; rfl
    rw [shift,ih,shift]
    apply congrArg (eval _ _ [])
    funext b
    cases b
    · exact eval_constant _ _ _ _
    · rfl

theorem eval_travel (tape : ℕ → Fin padded) (n : ℕ) (Q : Plan (Option α) D k)
    (t : ℕ) (E : Option α → Operator D) :
    eval (A.travel tape (n+1) Q) ((n+1)*A.steps.cost + t) [] E =
      eval (A.steps.step (tape 0)) A.steps.cost [] (fun b =>
        if b then eval (A.travel (fun i => tape (i+1)) n Q) (n*A.steps.cost + t) [] E
        else E none) := by
  simp only [travel,eval_bind,eval_walk,Bool.false_eq_true,ite_false,eval_constant]

theorem eval_start (tape : ℕ → Fin padded) (Q : Plan (Option α) D k)
    (t : ℕ) (E : Option α → Operator D) :
    eval (A.travel tape 0 Q) (0*A.steps.cost + t) [] E = eval Q t [] E := by
  rw [travel,eval_bind,walk,loop,eval_constant,ite_eq_left rfl]

end Scheme

end
end OwfCommit.CandidateCheck
