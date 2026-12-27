import OwfCommit.Recording.ResponseSampler.Loop

/-! Expose the first period of a clocked loop. The word comparison
only uses histories before the clock expires and the result comparison
uses a complete history. Both statements allow a zero period. -/
namespace OwfCommit.BranchCircuitFirst

open ClassicalInteraction
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {α : Type} {d k : ℕ} (a : α) (t : ℕ) (f : ℕ → α → Plan α d k)
    (h : List (Bits k))

local notation "rest" => (fun j => f (j+1))
local notation "after" => (f 0 a).output (h.take t)

theorem shift (m : ℕ) :
    atTick a t f h (m+1) = atTick after t rest (h.drop t) m := by
  induction m with
  | zero => rw [update]; simp
  | succ m ih =>
    rw [update,ih,update,List.drop_drop,show (m+1)*t = t+m*t by rw [Nat.succ_mul,add_comm]]

theorem final (m : ℕ) (length : h.length = (m+1)*t) :
    (loop a t f (m+1)).output h = (loop after t rest m).output (h.drop t) := by
  have eq : (h.drop t).length = m*t := by
    rw [List.length_drop,length,Nat.succ_mul,Nat.add_sub_cancel]
  rw [← done _ _ _ _ _ length,shift,done _ _ _ _ _ eq]

theorem command (m : ℕ) (lt : h.length < (m+1)*t) :
    (loop a t f (m+1)).word h =
      if h.length < t then (f 0 a).word h else (loop after t rest m).word (h.drop t) := by
  split
  · rename_i early
    have hi : h.length < (0+1)*t := by simpa using early
    rw [inside a t f (Nat.zero_lt_succ m) (by simp) hi]
    simp
  · rename_i late
    have pos : 0 < t := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt lt)
    let j := (h.drop t).length / t
    have low : j*t ≤ (h.drop t).length := Nat.div_mul_le_self _ _
    have high : (h.drop t).length < (j+1)*t :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have jm : j < m := (Nat.div_lt_iff_lt_mul pos).mpr (by
      rw [List.length_drop]
      rw [Nat.succ_mul] at lt
      omega)
    have lower : (j+1)*t ≤ h.length := by
      rw [List.length_drop] at low
      rw [Nat.succ_mul]; omega
    have upper : h.length < (j+1+1)*t := by
      rw [List.length_drop] at high
      rw [Nat.succ_mul]; omega
    rw [inside a t f (Nat.succ_lt_succ jm) lower upper,inside after t rest jm low high,
      shift,List.drop_drop,show (j+1)*t = t+j*t by rw [Nat.succ_mul,add_comm]]

end
end OwfCommit.BranchCircuitFirst
