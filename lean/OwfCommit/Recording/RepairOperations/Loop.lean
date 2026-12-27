import OwfCommit.Recording.RepairOperations.Plan
import OwfCommit.Arguments.Initialization.Loop

/-! Expose the source's recursive control as a bounded counted loop.
This equality covers every history, including impossible measurement words. -/
namespace OwfCommit.RepairOperation

open MeasuredProgramPlan ResponseSamplerLocal
open ProverInitializationScript (History)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

local notation "Boot" => ProverInitializationScript.Script
variable {d k : ℕ} {X Y Z : Type}

def view (P : Plan X d k) : Boot d k X := ⟨P.word,P.output⟩

private theorem discard_limit (P : Boot d k X) (m : ℕ) (Q : X → Boot d k Y) :
    (P.limit m).bind m Q = P.bind m Q := by
  unfold ProverInitializationScript.Script.limit ProverInitializationScript.Script.bind
  congr 1
  · funext h
    dsimp only
    by_cases e : h.length < m <;> simp [e,List.take_take]
  · simp [List.take_take]

private theorem bind_dead (Q : Bool → Boot d k Bool) (m : ℕ)
    (h : Q false = view (constant false)) :
    (view (constant false)).bind m Q = view (constant false) := by
  unfold ProverInitializationScript.Script.bind
  change (⟨fun t => if t.length < m then none else (Q false).word (t.drop m),
    fun t => (Q false).value (t.drop m)⟩ : Boot d k Bool) = _
  rw [h]
  simp [view,constant]

private theorem start_loop (f : ℕ → X → Boot d k X) (x : X) (m : ℕ) (Q : X → Boot d k Y) :
    (ProverInitializationScript.Script.loop m f x 0).bind (0*m) Q = Q x := by
  cases e : Q x
  simp [ProverInitializationScript.Script.loop,ProverInitializationScript.Script.bind,
    ProverInitializationScript.Script.replay,e]

private theorem assoc (P : Boot d k X) (m : ℕ) (Q : X → Boot d k Y) (n : ℕ)
    (R : Y → Boot d k Z) :
    (P.bind m Q).bind (m+n) R = P.bind m (fun x => (Q x).bind n R) := by
  unfold ProverInitializationScript.Script.bind
  congr 1
  · funext h
    dsimp only
    by_cases early : h.length < m
    · rw [ite_eq_left (by omega : h.length < m+n),ite_eq_left early,ite_eq_left early]
    · simp only [ite_eq_right early,List.length_drop,List.take_take,
        min_eq_left (Nat.le_add_right m n),List.drop_take,List.drop_drop,Nat.add_sub_cancel_left]
      by_cases mid : h.length < m+n
      · rw [ite_eq_left mid,ite_eq_left (by omega)]
      · rw [ite_eq_right mid,ite_eq_right (by omega)]
  · funext h
    simp only [List.take_take,min_eq_left (Nat.le_add_right m n),List.drop_take,
      List.drop_drop,Nat.add_sub_cancel_left]

private theorem run_first (f : ℕ → X → Boot d k X) (x : X) (m a : ℕ)
    (Q : X → Boot d k Y) :
    (ProverInitializationScript.Script.loop m f x (a+1)).bind ((a+1)*m) Q =
      (f 0 x).bind m (fun y =>
        (ProverInitializationScript.Script.loop m (fun i => f (i+1)) y a).bind (a*m) Q) := by
  induction a generalizing Q with
  | zero =>
    rw [ProverInitializationScript.Script.loop_step,discard_limit,Nat.succ_mul,assoc,start_loop]
    simp only [start_loop]
  | succ a ih =>
    rw [ProverInitializationScript.Script.loop_step,discard_limit,Nat.succ_mul (a+1),assoc,ih]
    congr 1
    funext y
    rw [ProverInitializationScript.Script.loop_step,discard_limit,Nat.succ_mul,assoc]

variable {padded estimates seeds : ℕ} (P : Steps padded estimates seeds d k)
def Steps.visit {n : ℕ} (tape : Fin n → Fin padded) (i : ℕ) (alive : Bool) : Boot d k Bool :=
  if h : i < n then
    if alive then view (P.step (tape ⟨i,h⟩)) else view (constant false)
  else view (constant false)

theorem Steps.as_loop (alive : Bool) (n : ℕ) (tape : Fin n → Fin padded) (j : Fin n) :
    view (P.run alive n tape j) =
      (ProverInitializationScript.Script.loop P.cost (P.visit tape) alive j.val).bind (j.val*P.cost)
        (fun b => view (P.atStop b)) := by
  induction n generalizing alive with
  | zero => exact j.elim0
  | succ n ih =>
    rw [Steps.run]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cases_zero,Fin.val_zero,start_loop]
    | succ j =>
      rw [Fin.cases_succ,Fin.val_succ,run_first]
      have next : (fun i => P.visit tape (i+1)) = P.visit (Fin.tail tape) := by
        funext i b
        by_cases ok : i < n
        · simp only [visit,dite_eq_left ok,dite_eq_left (Nat.succ_lt_succ ok)]
          rfl
        · simp only [visit,dite_eq_right ok,dite_eq_right (mt Nat.lt_of_succ_lt_succ ok)]
      rw [next]
      simp_rw [← ih]
      cases alive with
      | true =>
        simp only [ite_true,visit,dite_eq_left (Nat.zero_lt_succ _)]
        rfl
      | false =>
        have off : view (P.run false n (Fin.tail tape) j) = view (constant false) := by
          cases n with
          | zero => exact j.elim0
          | succ m =>
            rw [Steps.run]
            cases j using Fin.cases <;> simp [atStop]
        simp only [Bool.false_eq_true,ite_false,visit,dite_eq_left (Nat.zero_lt_succ _)]
        exact (bind_dead _ _ off).symm

end
end OwfCommit.RepairOperation
