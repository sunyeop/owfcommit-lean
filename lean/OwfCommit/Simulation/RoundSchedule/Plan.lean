import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierBranch

/-! Each scheduled step uses at most one measured verifier word. Its environment
is stored in a fixed-width slot, even when the controller chooses an idle step. -/
namespace OwfCommit.RoundSchedulePlan

open ClassicalInteraction Matrix FiniteGateSet
open scoped Classical
noncomputable section
set_option quotPrecheck false

structure Plan (d k : ℕ) where
  word : List (Bits k) → Option (SharedOpening.Word d d)
  accept : List (Bits k) → Bool

def pad {e : ℕ} (k : ℕ) (x : Bits e) : Bits k :=
  fun i => if h : i.val < e then x ⟨i.val,h⟩ else false

def bytes {k : ℕ} (hist : List (Bits k)) := hist.flatMap List.ofFn

def eval {d k : ℕ} (P : Plan d k) (t : ℕ) (hist : List (Bits k)) {r : ℕ}
    (ρ : JointOperator d r) : JointOperator d r :=
  match t with
  | 0 => if P.accept hist then ρ else 0
  | t+1 =>
    match P.word hist with
    | none => eval P t (hist ++ [fun _ : Fin k => false]) ρ
    | some W => ∑ i : Fin (2^W.env),
      let K := extendReference d r (MeasuredGateError.kraus d (2^W.env) W.columns i)
      eval P t (hist ++ [pad k ((basis W.env).symm i)]) (K * ρ * Kᴴ)

@[simp] theorem bytes_length {k : ℕ} (hist : List (Bits k)) :
    (bytes hist).length = hist.length * k := by
  induction hist with
  | nil => simp [bytes]
  | cons b hist ih => simp [bytes,Nat.succ_mul] at ih ⊢; omega

theorem pad_read {e k : ℕ} (fit : e ≤ k) (x : Bits e) : pad e (pad k x) = x := by
  funext i
  simp [pad,i.isLt,i.isLt.trans_le fit]

end
end OwfCommit.RoundSchedulePlan
