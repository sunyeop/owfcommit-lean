import OwfCommit.Recording.TrialSubspace.Tests
import OwfCommit.Recording.TrialSubspace.Surround

/-! Bounded CMSZ repair on the active slot. The last forward word and
workspace reset are executed after either success or the finite cutoff. -/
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

variable {d D k t s u : ℕ} {Y : Type} [Fintype Y] (I : Instrument Y d)

def unitRepair (P : Projection d) (accept : Y → Bool) (fuel : ℕ) : Instrument Unit d :=
  surround (OutputChannel.discard d (InstrumentDilation.workspace I)) (init I) (init_iso I)
    (thenBranch (restoreWork (good I accept) (observed I P) fuel)
      (fun _ => applyGate (forward I)))

def repairTicks (t u s fuel : ℕ) := 0 + ((t + cleanupTicks t fuel + u) + s)

def heal (A B : Run Bool D k t) (F : Run Unit D k u)
    (reset : Run Unit D k s) (fuel : ℕ) : Run Unit D k (repairTicks t u s fuel) :=
  packed (idle (t := 0) ()) (seq (restore A B fuel) (fun _ => F)) reset

def healLive (A B : Run Bool D k t) (F : Run Unit D k u)
    (reset : Run Unit D k s) (fuel : ℕ) : Run Bool D k (repairTicks t u s fuel) :=
  changeLabel (heal A B F reset fuel) (fun _ => true)

theorem live_exact (e : Fin d ↪ Fin D) (P : Run Unit D k t)
    {J : Instrument Unit d} (h : Exact e P.plan t J) :
    Exact e (changeLabel P (fun _ => true)).plan t (live J) := by
  intro E
  rw [eval_changeLabel, h]
  unfold ipull
  rw [Fintype.sum_bool, Fintype.sum_unique]
  change _ = (∑ j, (J.kraus () j)ᴴ * (E true).submatrix e e * J.kraus () j) + (∑ _ : Fin 0, _)
  have empty (f : Fin 0 → Operator d) : ∑ i, f i = 0 := by simp
  rw [empty, add_zero]
  rfl

variable (e : Fin d ↪ Fin D) (a : Fin (localDim I) ↪ Fin D)
    (A B : Run Bool D k t) (F : Run Unit D k u) (reset : Run Unit D k s)
    (P : Projection d) (accept : Y → Bool) (fuel : ℕ)
    (hblank : ∀ i, a (blank I i) = e i)
    (hA : Exact a A.plan t (good I accept).instrument)
    (hB : Exact a B.plan t (observed I P).instrument)
    (hF : Exact a F.plan u (applyGate (forward I))) (hr : Resets e a reset)
include hblank hA hB hF hr

theorem heal_exact :
    Exact e (heal A B F reset fuel).plan (repairTicks t u s fuel)
      (unitRepair I P accept fuel) :=
  packed_exact e a (idle (t := 0) ()) _ reset (init_iso I)
    (prepare_blank e I a hblank)
    (seq_exact a (restore A B fuel) (fun _ => F) (J := fun _ => applyGate (forward I))
      (restore_exact a A B hA hB fuel) (fun _ => hF)) hr

theorem healLive_exact :
    Exact e (healLive A B F reset fuel).plan (repairTicks t u s fuel)
      (repair I P accept fuel) :=
  live_exact e _ (heal_exact I e a A B F reset P accept fuel hblank hA hB hF hr)

end
end OwfCommit.TrialSubspace
