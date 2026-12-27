import OwfCommit.Recording.RepairOperations.Pull

/-! The adaptive plan keeps the stopping position and padded slot tape
private. Each completed step retains only the continuing bit. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open SourceStopExecution SourceStopExecution.Recorder
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

structure Steps (padded estimates seeds D k : ℕ) where
  estimate : Plan (Option (Fin estimates)) D k
  estimateTime : ℕ
  seed : Plan (Fin seeds) D k
  seedTime : ℕ
  operation : Fin estimates → Fin padded → Fin seeds → Plan Bool D k
  operationTime : ℕ

variable {padded estimates seeds D k T : ℕ}
  (S : Steps padded estimates seeds D k)

def Steps.step (c : Fin padded) : Plan Bool D k :=
  bind S.estimate S.estimateTime fun a =>
    match a with
    | none => constant false
    | some e => bind S.seed S.seedTime (S.operation e c)

def Steps.cost : ℕ := S.estimateTime + (S.seedTime + S.operationTime)

def Steps.atStop (alive : Bool) : Plan Bool D k :=
  if alive then bind S.estimate S.estimateTime (fun a => constant a.isSome) else constant false

def Steps.run (alive : Bool) : (n : ℕ) → (Fin n → Fin padded) → Fin n → Plan Bool D k
  | 0, _, j => j.elim0
  | n+1,tape,j => Fin.cases (S.atStop alive) (fun l =>
    if alive then bind (S.step (tape 0)) S.cost (fun b => run b n (Fin.tail tape) l)
    else constant false) j

def Steps.time (n : ℕ) := n * S.cost + S.estimateTime

theorem Steps.time_succ (n : ℕ) : S.time (n+1) = S.cost + S.time n := by
  rw [time,time,Nat.succ_mul]
  omega

structure Steps.Bounds : Prop where
  estimate : Bounded S.estimate S.estimateTime
  seed : Bounded S.seed S.seedTime
  operation : ∀ a c g, Bounded (S.operation a c g) S.operationTime

theorem Steps.bounded_step (ok : S.Bounds) (c : Fin padded) : Bounded (S.step c) S.cost := by
  unfold step cost
  apply bounded_bind _ _ _ ok.estimate
  intro a
  cases a with
  | none => exact bounded_constant _ _
  | some e => exact bounded_bind _ _ _ ok.seed (ok.operation e c)

theorem Steps.bounded_run (ok : S.Bounds) (alive : Bool)
    (n : ℕ) (tape : Fin n → Fin padded) (j : Fin n) :
    Bounded (S.run alive n tape j) (S.time n) := by
  induction n generalizing alive with
  | zero => exact j.elim0
  | succ n ih =>
    rw [run]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero,atStop]
      cases alive with
      | false => exact bounded_constant _ _
      | true =>
        rw [show S.time (n+1) = S.estimateTime + (n+1)*S.cost from Nat.add_comm _ _]
        exact bounded_bind _ _ _ ok.estimate (fun _ => bounded_constant _ _)
    | succ j =>
      rw [Fin.cases_succ, time_succ]
      cases alive with
      | false => exact bounded_constant _ _
      | true =>
        exact bounded_bind _ _ _ (S.bounded_step ok _) (fun b => ih b _ _)

end
end OwfCommit.RepairOperation
