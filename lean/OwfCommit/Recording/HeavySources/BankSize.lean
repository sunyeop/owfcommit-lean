import OwfCommit.Recording.HeavySources.RotationCost
import OwfCommit.Recording.HeavySources.ReachableWindow

/-! Allocate the retained bank once for the entire interaction. A private
stop in an earlier source copy need not reset any slot. -/
namespace OwfCommit.HeavyBankSize

open PublicHashKey Filter
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev P := (ExchangeGrammar.rule I.wire f).protocol (A I f).copies.protocol

def capacity (n T : ℕ) : ℕ := (P I f).rounds n*T + 1

instance (n T : ℕ) : NeZero (capacity I f n T) := ⟨Nat.succ_ne_zero _⟩

theorem fits (n T : ℕ) (normal : (A I f).normal n = true) (i : Fin ((A I f).copies.count n)) :
    FreshParent.sourceCut I.wire f n normal i*T + T ≤ capacity I f n T := by
  have lt := SourceCompletion.boundary_lt_horizon I.wire f n normal i (ExchangeGrammar.rule I.wire f)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right T (Nat.succ_le_of_lt lt)).trans (Nat.le_succ _)

/-- Total number of bank qubits and gate count for at most one advance
per used slot, for the concrete public protocol and source schedule. -/
theorem polynomial (hashWidth : ∃ c k : ℕ, ∀ n, F.input n ≤ c*(n+1)^k)
    (imageWidth : ∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k)
    (width : ℕ → ℕ) (work : ∃ c k : ℕ, ∀ n, width n ≤ c*(n+1)^k) (accuracy : ℕ) :
    ∃ a : ℕ, ∀ᶠ n in atTop,
      let N := capacity I f n (PublicModelSchedule.stops I f n accuracy)
      N * width n ≤ (n+1)^a ∧ (N-1)*(HeavyRotationCost.code N (width n)).length ≤ (n+1)^a := by
  obtain ⟨c,h,protocol⟩ := HonestTapeCost.protocolPolynomial I.wire f (ExchangeGrammar.rule I.wire f)
    hashWidth imageWidth
  obtain ⟨l,scheduled⟩ := PublicModelSchedule.polynomial I f hashWidth accuracy
  obtain ⟨q,b,hw⟩ := work
  let degree := (h+1+l)+1
  refine ⟨degree+(degree+(b+1)),?_⟩
  filter_upwards [scheduled,eventually_ge_atTop c,eventually_ge_atTop q,eventually_ge_atTop 1]
    with n sched hc hq hn
  let N := capacity I f n (PublicModelSchedule.stops I f n accuracy)
  have widthLe : width n ≤ (n+1)^(b+1) := (hw n).trans (by
    rw [pow_succ,mul_comm q]; exact Nat.mul_le_mul_left _ (hq.trans (Nat.le_succ n)))
  have rounds : (P I f).rounds n ≤ (n+1)^(h+1) := (Nat.le_add_left _ _).trans ((protocol n).trans (by
    rw [pow_succ,mul_comm c]; exact Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ n))))
  have used : (P I f).rounds n * PublicModelSchedule.stops I f n accuracy ≤ (n+1)^(h+1+l) := by
    rw [pow_add]
    exact Nat.mul_le_mul rounds sched.2.1
  have fit : N ≤ (n+1)^degree := by
    change (P I f).rounds n * _ + 1 ≤ (n+1)^((h+1+l)+1)
    rw [pow_succ]
    have nonzero : 0 < (n+1)^(h+1+l) := by positivity
    nlinarith
  have qubits : N*width n ≤ (n+1)^(degree+(b+1)) := by
    rw [pow_add]; exact Nat.mul_le_mul fit widthLe
  have outer : 1 ≤ (n+1)^degree := Nat.succ_le_of_lt (by positivity)
  constructor
  · exact qubits.trans ((Nat.le_mul_of_pos_left _ outer).trans_eq (pow_add (n+1) degree (degree+(b+1))).symm)
  · rw [HeavyRotationCost.code_length,pow_add]
    exact Nat.mul_le_mul ((Nat.sub_le N 1).trans fit)
      ((Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans qubits)

end
end OwfCommit.HeavyBankSize
