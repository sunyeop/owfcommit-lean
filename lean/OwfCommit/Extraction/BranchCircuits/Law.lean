import OwfCommit.Extraction.BranchCircuits.First
import OwfCommit.Extraction.BranchCircuits.State

/-! The loop agrees with the recursive campaign at every intermediate
word and on every completed output, including failed branches. -/
namespace OwfCommit.BranchCircuitLaw

open ClassicalInteraction
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open BranchCircuitState
open HonestSuffixCode (Point payload)
open ResponseSamplerOption (encode)
open RecorderConstructionNode (Row History tick next extend)
open RecorderConstructionBranch (Body run)
open ResponseSamplerLocal (map)

variable {D k : ℕ} (B : Body Point D k) (t : ℕ)

theorem stopped (m w pos selector j : ℕ) (h : List (Bits k)) :
    (loop none t (step B m w pos selector) j).word h = none ∧
      (loop none t (step B m w pos selector) j).output h = none := by
  induction j generalizing h with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [loop]
    simp only [ResponseSamplerLocal.bind,(ih h).1,(ih (h.take (j*t))).2]
    simp [step,act,constant]

theorem command (m w pos : ℕ) (s : Fin (m+1)) (prior : Word)
    (y : Bits (w+m)) (q : Point) (h : List (Bits k)) (lt : h.length < m*t) :
    (schedule B t m w pos s.val (initial prior y q)).word h =
      (run B t m w pos s y q).word h := by
  induction m generalizing pos prior q h with
  | zero => simp at lt
  | succ m ih =>
    unfold schedule
    rw [BranchCircuitFirst.command _ _ _ _ _ lt,first,shift,run]
    simp only [ResponseSamplerLocal.bind,ResponseSamplerLocal.map]
    by_cases early : h.length < t
    · rw [ite_eq_left early,ite_eq_left early]
    rw [ite_eq_right early,ite_eq_right early]
    cases e : (B pos (w+m) q (tick s) y).output (h.take t) with
    | none => exact (stopped B t _ _ _ _ _ _).1
    | some z =>
      rcases z with ⟨x,b,u,v⟩
      have less : (h.drop t).length < m*t := by
        rw [Nat.succ_mul] at lt
        rw [List.length_drop]
        omega
      exact ih (pos+1) (next s) (prior ++ (List.ofFn x ++ [b])) (Fin.tail v) u (h.drop t) less

theorem complete (m w pos : ℕ) (s : Fin (m+1)) (prior : Word)
    (y : Bits (w+m)) (q : Point) (h : List (Bits k)) (eq : h.length = m*t) :
    finish ((schedule B t m w pos s.val (initial prior y q)).output h) =
      result prior ((run B t m w pos s y q).output h) := by
  induction m generalizing pos prior q h with
  | zero =>
    rw [run]
    change encode HonestSuffixCode.cell (some (prior,q)) =
      encode HonestSuffixCode.cell (some (prior ++ [],q))
    rw [List.append_nil]
  | succ m ih =>
    unfold schedule
    rw [BranchCircuitFirst.final _ _ _ _ _ eq,first,shift,run]
    simp only [ResponseSamplerLocal.bind,ResponseSamplerLocal.map]
    cases e : (B pos (w+m) q (tick s) y).output (h.take t) with
    | none =>
      simp only [save,Option.map_none,(stopped B t _ _ _ _ _ _).2]
      rfl
    | some z =>
      rcases z with ⟨x,b,u,v⟩
      have size : (h.drop t).length = m*t := by
        rw [List.length_drop,eq,Nat.succ_mul,Nat.add_sub_cancel]
      exact (ih (pos+1) (next s) (prior ++ (List.ofFn x ++ [b])) (Fin.tail v) u (h.drop t) size).trans
        (prepend _ prior x b).symm

theorem output (m w pos : ℕ) (s : Fin (m+1))
    (y : Bits (w+m)) (q : Point) (h : List (Bits k)) (eq : h.length = m*t) :
    finish ((schedule B t m w pos s.val (initial [] y q)).output h) =
      encode payload ((run B t m w pos s y q).output h) :=
  (complete B t m w pos s [] y q h eq).trans (result_empty _)

end
end OwfCommit.BranchCircuitLaw
