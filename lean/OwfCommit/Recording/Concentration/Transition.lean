import OwfCommit.Recording.Concentration.Planes

/-! Spectral weights evolve by the match probability twice during each
P,Q pair. The unnormalized complement is accounted for by its Gram. -/
namespace OwfCommit.EstimateConcentrationTransition

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationSpectrum EstimateConcentrationCoin EstimateConcentrationPlanes
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ} (F : Frame d e) (B : Resolution (effect F))

def gram (p : ℝ) (b : Bool) : ℝ := if b then 1 else p*(1-p)

def amount (i : Fin d) (b : Bool) (σ : Operator d) : ℝ :=
  gram (B.value i) b * score (B.axis i) σ

def amplitude (p : ℝ) (b y c : Bool) : ℝ :=
  let a := (if c then p else 1) * (if b then 1 else 1-p)
  if y then a else (if b = c then 1 else 0) - a

theorem squared (p : ℝ) (b y c : Bool) :
    gram p c * (amplitude p b y c)^2 = step p b y * step p y c * gram p b := by
  cases b <;> cases y <;> cases c <;> simp [gram,amplitude,step] <;> ring

theorem eigen_right (i : Fin d) : B.axis i * effect F = B.value i • B.axis i := by
  have h := congrArg Matrix.conjTranspose (B.eigen i)
  have hE : (effect F)ᴴ = effect F := (compress_pos F.P F.J).isHermitian.eq
  rwa [Matrix.conjTranspose_mul,hE,Matrix.conjTranspose_smul,star_trivial,(B.pos i).isHermitian.eq] at h

theorem effect_compl (i : Fin d) : B.axis i * (1-effect F) = (1-B.value i) • B.axis i := by
  rw [Matrix.mul_sub,Matrix.mul_one,eigen_right,sub_smul,one_smul]

theorem enter_axis (i : Fin d) (c : Bool) :
    B.axis i * enter F c = (if c then B.value i else 1) • B.axis i := by
  cases c <;> simp [enter,eigen_right]

theorem leave_axis (i : Fin d) (b : Bool) :
    B.axis i * leave F b = (if b then 1 else 1-B.value i) • B.axis i := by
  cases b <;> simp [leave,effect_compl]

theorem transfer_axis (i : Fin d) (b y c : Bool) :
    B.axis i * transfer F b y c = amplitude (B.value i) b y c • B.axis i := by
  have prod : B.axis i * (enter F c * leave F b) =
      ((if c then B.value i else 1) * (if b then 1 else 1-B.value i)) • B.axis i := by
    rw [← Matrix.mul_assoc,enter_axis,Matrix.smul_mul,leave_axis,smul_smul]
  cases y with
  | true => exact prod
  | false =>
    simp only [transfer, amplitude, Bool.false_eq_true, ↓reduceIte, Matrix.mul_sub, prod,sub_smul]
    split <;> simp

theorem gram_axis (i : Fin d) (b : Bool) :
    B.axis i * ((embed F b)ᴴ * embed F b) = gram (B.value i) b • B.axis i := by
  cases b
  · change B.axis i * ((residual F)ᴴ * residual F) = _
    rw [gram_residual,← Matrix.mul_assoc,eigen_right,Matrix.smul_mul,effect_compl,smul_smul]
    rfl
  · simp [embed,F.iso,gram]

theorem amount_sum (b : Bool) (σ : Operator d) :
    ∑ i, amount F B i b σ = (load F b σ).trace.re := by
  rw [load,Matrix.trace_mul_cycle,← total_score B]
  apply Finset.sum_congr rfl
  intro i _
  unfold amount score
  rw [← Matrix.mul_assoc,gram_axis,Matrix.smul_mul,trace_scale]

theorem eigen_push {T E : Operator d} {x : ℝ} (he : E.PosSemidef)
    (eq : E * T = x • E) (σ : Operator d) :
    score E (push T σ) = x^2 * score E σ := by
  have adj := congrArg Matrix.conjTranspose eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,star_trivial,he.isHermitian.eq] at adj
  rw [← score_pb,CHVPublicSchedule.pullback,adj,Matrix.smul_mul,eq,smul_smul,score_smul,pow_two]

theorem pair_amount (i : Fin d) (b y c : Bool) (σ : Operator d) :
    amount F B i c (push (transfer F b y c) σ) =
      step (B.value i) b y * step (B.value i) y c * amount F B i b σ := by
  rw [amount,amount,eigen_push (B.pos i) (transfer_axis F B i b y c),← mul_assoc,squared,mul_assoc]

theorem amount_nonneg (i : Fin d) (b : Bool) {σ : Operator d} (pos : σ.PosSemidef) :
    0 ≤ amount F B i b σ := by
  have hp := value_nonneg B (compress_pos F.P F.J) i
  have hu := value_le B (compress_compl F.P F.J F.iso) i
  refine mul_nonneg ?_ (score_pos (B.pos i) pos)
  unfold gram
  split
  · norm_num
  · exact mul_nonneg hp (sub_nonneg.mpr hu)

end
end OwfCommit.EstimateConcentrationTransition
