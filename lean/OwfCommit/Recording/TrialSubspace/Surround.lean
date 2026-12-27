import OwfCommit.Recording.TrialSubspace.Base

/-! Preparation and discarding for an embedded finite register, including
the case in which a clean work register can be activated without a gate. -/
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

open private OwfCommit.OutputChannel.discardKraus from OwfCommit.Quantum.OutputChannel
open private OwfCommit.HeavySourceEstimate.product_indices from OwfCommit.Recording.HeavySources.SourceEstimate
open HeavyWorkspaceSender (Layout)

variable {d D k t s w u : ℕ} {X : Type} [Fintype X]

def extend (w : ℕ) (M : Operator d) : Operator (d*w) :=
  (Layout.product d w).extend (Layout.product d w) M

theorem discard_pull (M : Operator d) :
    (∑ j, ((OutputChannel.discard d w).kraus j)ᴴ * M * (OutputChannel.discard d w).kraus j) =
      extend w M := by
  ext x y : 1
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := finProdFinEquiv.surjective y
  have extentry : extend w M (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j)) =
      if i = j then M a b else 0 :=
    Layout.extend_entry (Layout.product d w) (Layout.product d w) M a b i j
  rw [extentry]
  simp [Matrix.sum_apply, Matrix.mul_apply, OutputChannel.discard,
    OwfCommit.OutputChannel.discardKraus, mul_ite, ite_and]
  by_cases h : i = j <;> simp [h, apply_ite (starRingEnd ℂ), ite_mul]

theorem surround_pull (B : Matrix (Fin (d*w)) (Fin d) ℂ) (iso : Bᴴ * B = 1)
    (I : Instrument X (d*w)) (E : X → Operator d) :
    ipull (surround (OutputChannel.discard d w) B iso I) E =
      Bᴴ * ipull I (fun x => extend w (E x)) * B := by
  unfold ipull
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  let C := OutputChannel.discard d w
  change (∑ p : Fin (I.rank x * C.rank),
      (C.kraus (finProdFinEquiv.symm p).2 * I.kraus x (finProdFinEquiv.symm p).1 * B)ᴴ *
        E x * (C.kraus (finProdFinEquiv.symm p).2 * I.kraus x (finProdFinEquiv.symm p).1 * B)) = _
  rw [OwfCommit.HeavySourceEstimate.product_indices (fun i j =>
    (C.kraus j * I.kraus x i * B)ᴴ * E x * (C.kraus j * I.kraus x i * B))]
  rw [← discard_pull]
  simp only [C, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable (e : Fin d ↪ Fin D) (a : Fin (d*w) ↪ Fin D)

def Prepares (B : Matrix (Fin (d*w)) (Fin d) ℂ) (P : Run Unit D k t) : Prop :=
  ∀ E : Unit → Operator D,
    (eval P.plan t [] E).submatrix e e = Bᴴ * ((E ()).submatrix a a) * B

def Resets (P : Run Unit D k t) : Prop :=
  ∀ E : Unit → Operator D,
    (eval P.plan t [] E).submatrix a a = extend w ((E ()).submatrix e e)

def packed (prep : Run Unit D k u) (P : Run X D k t) (reset : Run Unit D k s) :
    Run X D k (u + (t+s)) :=
  seq prep fun _ => seq P fun x => changeLabel reset fun _ => x

theorem packed_exact (prep : Run Unit D k u) (P : Run X D k t) (reset : Run Unit D k s)
    {B : Matrix (Fin (d*w)) (Fin d) ℂ} (iso : Bᴴ * B = 1) {I : Instrument X (d*w)}
    (hp : Prepares e a B prep) (hP : Exact a P.plan t I) (hr : Resets e a reset) :
    Exact e (packed prep P reset).plan (u+(t+s))
      (surround (OutputChannel.discard d w) B iso I) := by
  intro E
  unfold packed
  rw [eval_seq, hp, eval_seq, hP, surround_pull]
  unfold Resets at hr
  simp only [eval_changeLabel, hr, Function.comp_apply]

variable (J : Instrument X d) (f : Fin (localDim J) ↪ Fin D)

theorem blank_compress (M : Operator (localDim J)) :
    (init J)ᴴ * M * init J = compress J M := by
  ext i j : 1
  simp [init, InstrumentDilation.zeroEmbedding, Matrix.mul_apply, mul_ite, ite_mul,
    compress, blank]

theorem prepare_blank (h : ∀ i, f (blank J i) = e i) :
    Prepares e f (init J) (idle (t := t) (k := k) ()) := by
  intro E
  change (eval (constant ()) t [] E).submatrix e e = _
  rw [eval_constant, blank_compress]
  ext i j : 1
  simp only [compress, Matrix.submatrix_apply, h]

end
end OwfCommit.TrialSubspace
