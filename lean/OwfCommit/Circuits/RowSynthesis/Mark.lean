import OwfCommit.Circuits.RowSynthesis.Repeat
import OwfCommit.Circuits.RowSynthesis.Threshold

/-! A real-valued mark is not an extra gate. We use one sign bit on
a finite fair grid. The balanced signs outside the threshold cancel
when the grid is returned to the prepared state. -/
namespace OwfCommit.RowSynthesisMark

open Matrix RowSynthesisBank RowSynthesisProbe RowSynthesisHadamard
open RowSynthesisMoments RowSynthesisRepeat RowSynthesisDecision
open RowSynthesisCoin RowSynthesisThreshold
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A B Z : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z] {n m : ℕ}

def layer (A : Type) [DecidableEq A] (f : Bits n → Bool) :=
  Matrix.blockDiagonal fun h => phase (f h) • (1:Matrix A A ℂ)

theorem layer_gram (f : Bits n → Bool) : (layer A f)ᴴ * layer A f = 1 := by
  apply block_gram
  intro h
  cases f h <;> simp [phase]

def mark (A : Type) [DecidableEq A] (f : Bits n → Z → Bool) :=
  Matrix.blockDiagonal (fun z => layer A (fun h => f h z))

theorem mark_gram (f : Bits n → Z → Bool) : (mark A f)ᴴ * mark A f = 1 :=
  block_gram _ fun _ => layer_gram _

def mean (f : Bits n → Z → Bool) (h : Bits n) : ℝ :=
  (Fintype.card Z : ℝ)⁻¹ * ∑ z, phase (f h z)

def enter (W : Matrix A A ℂ) (K : Matrix A B ℂ) (n : ℕ)
    (Z : Type) [Fintype Z] :=
  fair (A × Bits n) Z * probes W n * blank A (zero n) * K

omit [Fintype B] [DecidableEq Z] in
theorem enter_gram [Nonempty Z] {W : Matrix A A ℂ} {K : Matrix A B ℂ}
    (g : Wᴴ * W = 1) (k : Kᴴ * K = 1) :
    (enter W K n Z)ᴴ * enter W K n Z = 1 := by
  simp only [enter,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fair _ _)ᴴ (fair _ _), fair_gram,Matrix.one_mul,
    ← Matrix.mul_assoc (probes W n)ᴴ (probes W n), repeat_gram W g,Matrix.one_mul,
    ← Matrix.mul_assoc (blank _ _)ᴴ (blank _ _),blank_gram,Matrix.one_mul,k]

theorem layer_action (W : Matrix A A ℂ) (f : Bits n → Bool) :
    (bank (path W n))ᴴ * layer A f * bank (path W n) =
      marked W (fun h => phase (f h)) := by
  rw [layer, Matrix.mul_assoc, controlled, bank_pair]
  simp only [Matrix.smul_mul, Matrix.one_mul,Matrix.mul_smul,marked]

omit [Fintype B] [DecidableEq B] in
theorem averaged (W : Matrix A A ℂ) (K : Matrix A B ℂ) (f : Bits n → Z → Bool) :
    (enter W K n Z)ᴴ * mark A f * enter W K n Z = Kᴴ * marked W (mean f) * K := by
  let U := fair (A × Bits n) Z
  let V := bank (path W n)
  have e : enter W K n Z = U * V * K := by
    rw [enter,Matrix.mul_assoc _ (probes W n),repeat_blank]
  rw [e,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  have assoc : Kᴴ * (Vᴴ * Uᴴ) * mark A f * (U*V*K) =
      Kᴴ * (Vᴴ * (Uᴴ * mark A f * U) * V) * K := by simp only [Matrix.mul_assoc]
  rw [assoc]
  apply congrArg (fun T => Kᴴ * T * K)
  unfold U V mark
  rw [fair_controlled,Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [layer_action,marked]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.sum_smul, smul_smul,mean]

def vote (h : Bits n) (_ : Unit) := decide (2 * zeros h < n)

theorem vote_mean : mean (@vote n) = (@majority n) := by
  funext h
  by_cases p : 2 * zeros h < n
  · simp [mean,vote,p,phase,majority,Nat.not_le.mpr p]
  · simp [mean,vote,p,phase,majority,Nat.not_lt.mp p]

def testSign (c : Coin) (m : ℕ) (h : Bits n) (z : Fin m × Bool) :=
  if accept c.total (numerator c) n (zeros h) m (z.1.val+1) then true else z.2

theorem sign_sum (c : Coin) (hn : 0 < n) (h : Bits n) :
    ∑ z : Fin m × Bool, phase (testSign c m h z) = -2 * level (1-2*c.η) m h := by
  let l := level (1-2*c.η) m h
  have p : l ≤ m := level_le (by linarith [c.η_le]) (by linarith [c.η_pos]) m h
  have e (i : Fin m) : (∑ b : Bool, phase (testSign c m h (i,b))) =
      if i.val < l then (-2:ℝ) else 0 := by
    rw [Fintype.sum_bool]
    simp only [testSign,coin_test c hn]
    unfold l
    split <;> norm_num [phase]
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < l then (-2:ℝ) else 0),← Finset.sum_filter]
  have eq : (Finset.range m).filter (fun i => i < l) = Finset.range l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem test_mean (c : Coin) (hn : 0 < n) :
    mean (@testSign n c m) = @rounded n (1-2*c.η) m := by
  funext h
  rw [mean,sign_sum c hn,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat, rounded,div_eq_mul_inv,mul_inv]
  ring

end
end OwfCommit.RowSynthesisMark
