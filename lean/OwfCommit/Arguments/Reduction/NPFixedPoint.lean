import OwfCommit.Arguments.Reduction.NPFormula

/-! A topologically ordered circuit stabilizes after one sweep per wire.
The gate constraints describe exactly the fixed points with true output. -/
namespace OwfCommit.CircuitNP
open _root_.OwfCommit.Sat

variable {v : ℕ} (C : Circuit v) (s : Assignment v)

theorem input_wire (t : ℕ) (i : Fin (v+1)) (h : i.val < C.width) :
    layer C s t i = s i := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [layer,step,h,ite_true] using ih

theorem stable (t : ℕ) (i : Fin (v+1)) (hi : i.val < t) :
    layer C s t i = layer C s (t+1) i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    by_cases h : i.val < C.width
    · rw [input_wire C s _ i h,input_wire C s _ i h]
    change step C (layer C s t) i = step C (layer C s (t+1)) i
    by_cases gate : C.nand i = true
    · obtain ⟨l,r⟩ := C.earlier i (by omega) gate
      simp only [step,h,ite_false,gate,ite_true,ih (C.left i) (by omega),
        ih (C.right i) (by omega)]
    · simp [step,h,gate]

theorem run_fixed : step C (run C s) = run C s := by
  funext i
  exact (stable C s (v+1) i i.isLt).symm

theorem run_of_fixed (h : step C s = s) : run C s = s := by
  suffices ∀ t, layer C s t = s from this (v+1)
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [layer,ih,h]

def hit (i : Fin (v+1)) (k : ℕ) : Prop :=
  ∃ z, localClause C i k z (s z) = true

theorem hit_input (i : Fin (v+1)) (k : ℕ) (h : i.val < C.width) :
    hit C s i k := ⟨i,by simp [localClause,h]⟩

theorem hit_const (i : Fin (v+1)) (k : ℕ) (h : ¬i.val < C.width)
    (hc : C.nand i = false) : hit C s i k ↔ s i = C.constant i := by
  simp [hit,localClause,h,hc]

theorem hit_zero (i : Fin (v+1)) (h : ¬i.val < C.width) (hc : C.nand i = true) :
    hit C s i 0 ↔ s i = false ∨ s (C.left i) = false ∨ s (C.right i) = false := by
  simp [hit,localClause,h,hc,and_or_left,exists_or,or_assoc]

theorem hit_one (i : Fin (v+1)) (h : ¬i.val < C.width) (hc : C.nand i = true) :
    hit C s i 1 ↔ s i = true ∨ s (C.left i) = true := by
  simp [hit,localClause,h,hc,and_or_left,exists_or]

theorem hit_two (i : Fin (v+1)) (h : ¬i.val < C.width) (hc : C.nand i = true) :
    hit C s i 2 ↔ s i = true ∨ s (C.right i) = true := by
  simp [hit,localClause,h,hc,and_or_left,exists_or]

theorem hits_iff (i : Fin (v+1)) :
    (hit C s i 0 ∧ hit C s i 1 ∧ hit C s i 2) ↔ step C s i = s i := by
  by_cases h : i.val < C.width
  · exact iff_of_true ⟨hit_input C s i _ h,hit_input C s i _ h,hit_input C s i _ h⟩
      (by simp [step,h])
  cases hc : C.nand i with
  | false => simp [hit_const C s i _ h hc,step,h,hc,eq_comm]
  | true =>
    rw [hit_zero C s i h hc,hit_one C s i h hc,hit_two C s i h hc]
    cases s i <;> cases hl : s (C.left i) <;> cases hr : s (C.right i) <;>
      simp [step,h,hc,hl,hr]

end OwfCommit.CircuitNP
