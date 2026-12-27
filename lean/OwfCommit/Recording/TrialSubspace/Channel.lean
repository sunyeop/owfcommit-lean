import OwfCommit.Recording.TrialSubspace.Surround

/-! Exact scheduling with a prescribed terminal channel. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.HeavySourceEstimate.product_indices from OwfCommit.Recording.HeavySources.SourceEstimate

variable {d D k t s w u : ℕ} {X : Type} [Fintype X]

def cpull (C : OutputChannel.Channel (d*w) d) (M : Operator d) : Operator (d*w) :=
  ∑ j, (C.kraus j)ᴴ * M * C.kraus j

theorem surround_channel (C : OutputChannel.Channel (d*w) d) (B : Matrix (Fin (d*w)) (Fin d) ℂ) (iso : Bᴴ * B = 1)
    (I : Instrument X (d*w)) (E : X → Operator d) :
    ipull (surround C B iso I) E =
      Bᴴ * ipull I (fun x => cpull C (E x)) * B := by
  unfold ipull
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ p : Fin (I.rank x * C.rank),
      (C.kraus (finProdFinEquiv.symm p).2 * I.kraus x (finProdFinEquiv.symm p).1 * B)ᴴ *
        E x * (C.kraus (finProdFinEquiv.symm p).2 * I.kraus x (finProdFinEquiv.symm p).1 * B)) = _
  rw [OwfCommit.HeavySourceEstimate.product_indices (fun i j =>
    (C.kraus j * I.kraus x i * B)ᴴ * E x * (C.kraus j * I.kraus x i * B))]
  simp only [cpull, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable (e : Fin d ↪ Fin D) (a : Fin (d*w) ↪ Fin D)


def Erases (C : OutputChannel.Channel (d*w) d) (P : Run Unit D k t) : Prop :=
  ∀ E : Unit → Operator D,
    (eval P.plan t [] E).submatrix a a = cpull C ((E ()).submatrix e e)

theorem packed_channel {C : OutputChannel.Channel (d*w) d} (prep : Run Unit D k u) (P : Run X D k t) (reset : Run Unit D k s)
    {B : Matrix (Fin (d*w)) (Fin d) ℂ} (iso : Bᴴ * B = 1) {I : Instrument X (d*w)}
    (hp : Prepares e a B prep) (hP : Exact a P.plan t I) (hr : Erases e a C reset) :
    Exact e (packed prep P reset).plan (u+(t+s))
      (surround C B iso I) := by
  intro E
  unfold packed
  rw [eval_seq, hp, eval_seq, hP, surround_channel]
  unfold Erases at hr
  simp only [eval_changeLabel, hr, Function.comp_apply]



end
end OwfCommit.TrialSubspace
