import OwfCommit.Recording.TrialSubspace.Uniform
import OwfCommit.Recording.TrialSubspace.Bank
import OwfCommit.Simulation.StateRecovery.Spectator

/-! Source estimate and guarded local repair at a fixed public prefix.
The physical dilation may use distinct work coordinates. -/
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

open Bank (Factors up label slotRepair)
open HeavyWorkspaceSender (Layout)

variable {d D k p q w : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

def decoder (e : Fin (2^p) ↪ Fin (2^q)) (hp : p ≤ k) (hq : q ≤ k)
    (R : Run Unit (2^q) k 1) (M : Run Bool (2^q) k 1) (W : Run Unit (2^q) k 1) :
    Run Unit (2^q) k 6 := mixedDecoder R M W (uniformReset e hp hq)

theorem decoder_erases (e : Fin (2^p) ↪ Fin (2^q)) (hp : p ≤ k) (hq : q ≤ k)
    (a : Fin (2^p * w) ↪ Fin (2^q)) (B : Matrix (Fin (2^p * w)) (Fin (2^p)) ℂ)
    (iso : Bᴴ * B = 1) (z : Fin w)
    (V : unitaryGroup (Fin (2^p * w)) ℂ) (R : Run Unit (2^q) k 1)
    (M : Run Bool (2^q) k 1) (W : Run Unit (2^q) k 1)
    (hv : (V : Operator (2^p * w)) * InstrumentDilation.zeroEmbedding (2^p) z = B)
    (hr : Exact a R.plan 1 (applyGate (star V)))
    (hm : Reads a (isBlank z) M) (hw : Resets e a W) :
    Erases e a (StateRecoveryChannel.channel B iso) (decoder e hp hq R M W) :=
  decoder_exact e a B iso z V R M W _ hv hr hm hw (uniform_exact e hp hq)

variable {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim}
    {G : PhysicalReadout.Dilation d} {H : PhysicalReadout.Dilation L.dim}
    (equal : H.initᴴ * H.accept * H.init = up L (G.initᴴ * G.accept * G.init))
    (pairs : ℕ) (e : Fin d ↪ Fin D)

include equal in
theorem estimate_lift {t : ℕ} (P : Plan (Option (Fin (2*(pairs+1)+1))) D k)
    (ok : Exact e P t (estimator G pairs))
    (A : Option (Fin (2*(pairs+1)+1)) → Operator D) :
    up L ((eval P t [] A).submatrix e e) =
      ipull (estimator H pairs) (fun x => up L ((A x).submatrix e e)) := by
  rw [ok]
  exact (StateRecoverySpectator.factors L G H equal pairs
    (fun x => (A x).submatrix e e)).symm

include equal in
theorem source_lift (trial : Factors L J K) (f : Option X → Z)
    (accept : Option (Fin (2*(pairs+1)+1)) → Bool) (fuel : ℕ)
    (a : Fin (localDim J) ↪ Fin D) (b : Fin (localDim (Bank.active J (estimator G pairs))) ↪ Fin D)
    (C : Components Z D k)
    (h : Valid J (Bank.active J (estimator G pairs)) (label J f) accept e a b C)
    (A : Bool → Operator D) :
    up L ((eval (source C fuel).plan (duration fuel) [] A).submatrix e e) =
      localPull K (label K f) (slotRepair K (estimator H pairs) f accept fuel)
        (fun x => up L ((A x).submatrix e e)) :=
  trial.local_exact (StateRecoverySpectator.factors L G H equal pairs)
    f accept fuel e _ (source_exact J _ _ _ e a b C h fuel) A

section Physical
variable (G₀ : PhysicalReadout.Dilation (2^p))
    (e₀ : Fin (2^p) ↪ Fin (2^q)) (hp : p ≤ k) (hq : q ≤ k)
    (a : Fin (2^p * (3*G₀.workspace)) ↪ Fin (2^q))
    (blank : Fin (3*G₀.workspace))
    (rotation preparation : unitaryGroup (Fin (2^p * (3*G₀.workspace))) ℂ)
    (flag : Fin (2^p * (3*G₀.workspace)) → Bool)
    (F₁ R₁ F₂ R₂ : Run Unit (2^q) k 1) (M₁ M₂ : Run Bool (2^q) k 1)
    (W : Run Unit (2^q) k 1)

def estimateTicks (pairs : ℕ) := 1 + (scoredTicks 3 pairs + 6)

theorem estimateTicks_eq (pairs : ℕ) : estimateTicks pairs = 12*(pairs+1) + 7 := by
  rw [estimateTicks, scoredTicks, ticks_eq, cleanupTicks_eq]
  ring

def planned (pairs : ℕ) : Run (Option (Fin (2*(pairs+1)+1))) (2^q) k (estimateTicks pairs) :=
  estimate F₂ (rotate F₁ M₁ R₁) (rotate R₂ M₂ F₂)
    (decoder e₀ hp hq R₂ M₂ W) pairs

theorem planned_exact (pairs : ℕ)
    (ha : ∀ i, a (finProdFinEquiv (i,blank)) = e₀ i)
    (rot : (testA G₀).op = GroupedRepair.projector rotation flag true)
    (init : (preparation : Operator (2^p * (3*G₀.workspace))) *
      InstrumentDilation.zeroEmbedding (2^p) blank = HeavySourceEstimate.Layout.J G₀)
    (hf₁ : Exact a F₁.plan 1 (applyGate rotation))
    (hr₁ : Exact a R₁.plan 1 (applyGate (star rotation)))
    (hm₁ : Reads a flag M₁)
    (hf₂ : Exact a F₂.plan 1 (applyGate preparation))
    (hr₂ : Exact a R₂.plan 1 (applyGate (star preparation)))
    (hm₂ : Reads a (isBlank blank) M₂)
    (he : Resets e₀ a W) :
    Exact e₀ (planned e₀ hp hq F₁ R₁ F₂ R₂ M₁ M₂ W pairs).plan (estimateTicks pairs)
      (estimator G₀ pairs) :=
  estimate_exact G₀ e₀ a F₂ (rotate F₁ M₁ R₁) (rotate R₂ M₂ F₂)
    (decoder e₀ hp hq R₂ M₂ W) pairs
    (prep_gate e₀ a _ blank preparation F₂ ha init hf₂)
    (rotate_test a rotation flag F₁ M₁ R₁ hf₁ hm₁ hr₁ _ rot)
    (return_test a _ blank preparation F₂ R₂ M₂ _ (HeavySourceEstimate.Layout.Q_eq G₀) init hf₂ hr₂ hm₂)
    (decoder_erases e₀ hp hq a _ (HeavySourceEstimate.Layout.J_iso G₀) blank preparation R₂ M₂ W
      init hr₂ hm₂ he)

end Physical

end
end OwfCommit.TrialSubspace
