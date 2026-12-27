import OwfCommit.Recording.TrialSubspace.Tests
import OwfCommit.Recording.TrialSubspace.Channel
import OwfCommit.Simulation.StateRecovery.Channel

/-! Compile the measured history estimator on a fresh test workspace. -/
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

variable {d D k t u s : ℕ}

def testA (G : PhysicalReadout.Dilation d) : Projection (d * (3*G.workspace)) :=
  ⟨Layout.P G, Layout.P_adjoint G, Layout.P_squared G⟩

def testB (G : PhysicalReadout.Dilation d) : Projection (d * (3*G.workspace)) :=
  ⟨Layout.Q G, Layout.Q_adjoint G, Layout.Q_squared G⟩

def count (pairs : ℕ) (h : Fin (2*(pairs+1)) → Bool) : Option (Fin (2*(pairs+1)+1)) :=
  some ⟨repetitions (2*(pairs+1)) true h, Nat.lt_succ_of_le (repetitions_le _ _ _)⟩

def estimate (prep : Run Unit D k u) (P Q : Run Bool D k t)
    (reset : Run Unit D k s) (pairs : ℕ) :
    Run (Option (Fin (2*(pairs+1)+1))) D k (u + (scoredTicks t pairs + s)) :=
  changeLabel (packed prep (scored P Q pairs) reset) (count pairs)

theorem estimate_exact (G : PhysicalReadout.Dilation d)
    (e : Fin d ↪ Fin D) (a : Fin (d * (3*G.workspace)) ↪ Fin D)
    (prep : Run Unit D k u) (P Q : Run Bool D k t)
    (reset : Run Unit D k s) (pairs : ℕ)
    (hp : Prepares e a (Layout.J G) prep)
    (hP : Exact a P.plan t (testA G).instrument)
    (hQ : Exact a Q.plan t (testB G).instrument)
    (hr : Erases e a (StateRecoveryChannel.channel (Layout.J G) (Layout.J_iso G)) reset) :
    Exact e (estimate prep P Q reset pairs).plan (u + (scoredTicks t pairs + s))
      (estimator G pairs) :=
  change_exact e (packed prep (scored P Q pairs) reset) (count pairs)
    (packed_channel e a prep _ reset (Layout.J_iso G) hp
      (scored_exact a P Q hP hQ pairs) hr)

end
end OwfCommit.TrialSubspace
