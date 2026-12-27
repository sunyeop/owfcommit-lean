import OwfCommit.Circuits.RowSynthesis.Fourier
import OwfCommit.Circuits.RowSynthesis.Correction

/-! The successful CHV Record columns can be realized to inverse
polynomial accuracy by a Fourier query, controlled Hadamard tests and
a rounded mark. The error below is for the stack of all output labels. -/
namespace OwfCommit.RowSynthesisRecord

open Matrix ClassicalInteraction HeavyParentInstrument
open RowSynthesisBank RowSynthesisFourier RowSynthesisCorrection
open CHVIdealStrategy RowSynthesisSpectral
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 700000

theorem stack_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] [DecidableEq A]
    (V : B → Matrix A C ℂ) (X Y : B → Matrix A A ℂ) (ε : ℝ)
    (iso : ∑ b, (V b)ᴴ * V b = 1)
    (err : ∀ b, (X b - Y b)ᴴ * (X b - Y b) ≤ ε • (1:Matrix A A ℂ)) :
    (∑ b, (X b * V b - Y b * V b)ᴴ * (X b * V b - Y b * V b)) ≤ ε • (1:Matrix C C ℂ) := by
  rw [← iso,Finset.smul_sum]
  apply Finset.sum_le_sum
  intro b _
  have h := (Matrix.le_iff.mp (err b)).conjTranspose_mul_mul_same (V b)
  rw [← Matrix.sub_mul,Matrix.conjTranspose_mul]
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc] using h

variable {d w n m : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
  {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/2)
local notation "R" => CHVFullSpaceNode.rows P
local notation "D" => CHVFullSpaceNode.dim P
local notation "K" => fair (Fin D) (Bits w)

def correction (η : ℝ) (n m : ℕ) (y : Bits (w+1)) :=
  estimate (oracle P y) K (1-2*η) n m

def column (η : ℝ) (n m : ℕ) (y : Bits (w+1)) :=
  correction P η n m y * fourier P y

def ideal (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits (w+1)) :=
  (CHVFullSpaceNode.record P η hp hu).instrument.kraus (some y) (0:Fin 1)

def analytic (η : ℝ) (y : Bits (w+1)) :=
  target (1-2*η) (Kᴴ * oracle P y * K)

theorem correct (y : Bits (w+1)) :
    analytic P η y * fourier P y = ideal P η hp hu y := by
  have pos : (1 + (2*(1-2*η)) • bias R y).PosSemidef := by
    rw [← doubledGram R]
    exact (coinGram_posDef R η hp hu y).posSemidef.smul (by norm_num : (0:ℝ) ≤ 2)
  rw [analytic, compressed, target, smul_smul, mul_comm (1-2*η) 2, fourier_eq,
    record_correction _ _ pos]
  rfl

theorem aggregate (hn : 0 < n) (hm : 0 < m) :
    ∑ y : Bits (w+1), (column P η n m y - ideal P η hp hu y)ᴴ *
      (column P η n m y - ideal P η hp hu y) ≤ sqError (1-2*η) n m • (1:Operator D) := by
  simp_rw [column,← correct P hp hu]
  apply stack_bound (fourier P) (correction P η n m) (analytic P η) _ (complete P)
  intro y
  exact error_gram (oracle P y) K (block_herm _ (twist_herm P y))
    (block_gram _ (twist_unit P y)) fair_gram (by linarith : 0 ≤ 1-2*η) (by linarith) hn hm

theorem error (hn : 0 < n) (hm : 0 < m) :
    ‖bank (column P η n m) - bank (ideal P η hp hu)‖^2 ≤ sqError (1-2*η) n m := by
  apply norm_of_gram
  · unfold sqError
    apply div_nonneg (by positivity) (by linarith)
  · change (bank (fun y => column P η n m y - ideal P η hp hu y))ᴴ *
      bank (fun y => column P η n m y - ideal P η hp hu y) ≤ _
    rw [bank_pair]
    exact aggregate P hp hu hn hm

end
end OwfCommit.RowSynthesisRecord
