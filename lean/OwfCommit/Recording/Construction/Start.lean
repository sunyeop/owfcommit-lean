import OwfCommit.Recording.ResponseSampler.Mass
import OwfCommit.Circuits.MeasuredPrograms.Events
import OwfCommit.Circuits.EffectBounds.Challenge

/-! Conversion from a related initial state and a final readout to the exact success probability of a single adaptive device. -/
namespace OwfCommit.RecorderConstructionStart

open ClassicalInteraction Matrix
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan Bounded eval)
open ResponseSamplerLocal (bind constant eval_bind eval_constant)
open ResponseSamplerLink (Relation Live Final)
open ResponseSamplerEmbed (Realizes Reads pull_constant)
open EffectBound (pull pull_continueWith)
open scoped Classical
open ResponseSamplerMass (Starts)
open ResponseSamplerLocal (bounded_bind)
open MeasuredProgramEvents (score)
open InverterTapeTheorem (accepts success)
open CHVJointOracle (labels)
open EffectBound (indicator labels_score)
open ProverInstruments (State)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d p k n m s t : ℕ} {R : Relation d (2^p)}
  {init : Plan Unit (2^p) k} {run : Plan (Option (Bits n)) (2^p) k}
  {W : Program (Option (Bits n)) d} {ρ : State d}

def program (init : Plan Unit (2^p) k) (s : ℕ) (run : Plan (Option (Bits n)) (2^p) k) :=
  bind init s (fun _ => run)

theorem bounded (hi : Bounded init s) (hr : Bounded run t) :
    Bounded (program init s run) (s+t) :=
  bounded_bind _ _ _ hi fun _ => hr

theorem agreement (start : Starts R ρ init s) (final : Final R run t W)
    (f : Bits n → Bits m) (y : Bits m) :
    success f y (labels W ρ) =
      score (fun _ : Bits 0 => program init s run) (s+t) (accepts f y) := by
  have eq := start _ _ (final (accepts f y) rfl)
  rw [success,labels_score]
  rw [score,program]
  simp only [Bits,eval_bind,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    pow_zero,inv_one,one_mul,one_smul]
  exact eq

end

end OwfCommit.RecorderConstructionStart
