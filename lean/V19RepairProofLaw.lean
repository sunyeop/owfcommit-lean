import V19RepairProofObservation
import V19CommonRootReachSource

/-! Probability laws for two estimates and for the recorded repair
cycle. Posterior weights restore the unnormalized states even on a
zero-probability branch. The coarse record includes its failure bin. -/
namespace OwfCommit.V19RepairProofLaw

open Matrix ClassicalInteraction InteractiveHashing V19CHVSetupBound
open ProverInstruments V19HeavySourceEstimate V19BoundProofMass V19CHVPublicSchedule
open SourceRootReadout SourceStopExecution InstrumentComposition
open V19RepairProofPlanes V19RepairProofGentle V19UniformEstimateRepair V19CMSZCompletion
open V19PublicRepairSchedule (η δ)
open V19EstimateProofRestore (score_sum_state)
open V19RepairProofSelection
open private OwfCommit.V19HeavySourceEstimate.law_real from V19HeavySourceEstimate
open V19RepairProofEvents V19RepairProofObservation V19HeavySourceRepairLaw
open SourceStopExecution.Recorder V19HeavySourceEstimate.FixedSeed SourceRepairCost
open private OwfCommit.SourceRootReadout.eventProb_bind from SourceRootReadout
open private OwfCommit.V19HeavySourceEstimate.FixedSeed.eventProb_map
  OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst from V19HeavySourceEstimate
open private OwfCommit.V19CommonRootReachSource.recovered_density from V19CommonRootReachSource
open private OwfCommit.SourceStopExecution.Quantum.projector from SourceStopExecution
open private OwfCommit.GroupedRepair.select from GroupedRepair
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option allowUnsafeReducibility true in
attribute [local irreducible] Quantum.law eventProb Quantum.posterior
  V19HeavySourceRepairLaw.terminalPair V19HeavySourceEstimate.FixedSeed.repairedPairSeed
  V19RepairProofObservation.combined V19BoundProofMass.score
set_option backward.isDefEq.respectTransparency false

variable {d sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (A : Operations sites padded d estimates seeds indices fingerprints Image)
  (v : Label estimates → ℝ) (c : Fin padded) (g : Fin seeds)
  (live : ∀ ρ, Quantum.law A.estimate ρ none = 0)

theorem weighted {X : Type} [Fintype X] (I : Instrument X d) (x : X) (ρ : State d)
    (E : Operator d) :
    (Quantum.law I ρ x).toReal * score E (Quantum.posterior I ρ x).density =
      score E (branchOperator I x ρ.density) := by
  rw [← score_scale,Quantum.posterior_weight]
  rfl

include live in
theorem terminal (a : ℝ) (ρ : State d) :
    eventProb (terminalPair A ⟨true,ρ⟩) (fun p => a/2 < |v p.1-v p.2|) =
      ∑ x, (Quantum.law A.estimate ρ x).toReal *
        score (far A.estimate v (a/2) x) (Quantum.posterior A.estimate ρ x).density := by
  rw [terminalPair,OwfCommit.SourceRootReadout.eventProb_bind]
  apply Finset.sum_congr rfl
  intro x _
  change (Quantum.law A.estimate ρ x).toReal * _ = _
  cases x with
  | none => rw [live,ENNReal.toReal_zero,zero_mul,zero_mul]
  | some i =>
    rw [OwfCommit.V19HeavySourceEstimate.FixedSeed.eventProb_map]
    exact congrArg ((Quantum.law A.estimate ρ (some i)).toReal * ·)
      (event_law A.estimate (fun y => a/2 < |v (some i)-v y|)
        (Quantum.posterior A.estimate ρ (some i)))

include live in
theorem terminal_score (a : ℝ) (ρ : State d) :
    eventProb (terminalPair A ⟨true,ρ⟩) (fun p => a/2 < |v p.1-v p.2|) =
      score (repeatEffect A.estimate v a) ρ.density := by
  rw [terminal A v live,repeatEffect,score_sum]
  simp only [weighted,before_score]

theorem weighted_read (ρ : State d) (i : Fin estimates) (z : Record indices fingerprints) :
    (Quantum.law (Quantum.measure (A.read c g)) (A.prepared ρ i) z).toReal •
        (A.repairedInput ρ i c g z).density =
      push (damage A.lookahead (A.read c g) z).op (Quantum.posterior A.estimate ρ (some i)).density :=
  by
    have heq : V19CommonRootReachSource.pullback A c g z =
        (damage A.lookahead (A.read c g) z).op := by
      simp only [V19CommonRootReachSource.pullback, damage, pull,
        OwfCommit.SourceStopExecution.Quantum.projector, OwfCommit.GroupedRepair.select]
      congr 3
      funext j
      by_cases h : A.read c g j = z <;> simp [h]
    rw [OwfCommit.V19CommonRootReachSource.recovered_density,heq]
    rfl

theorem observed_branch (a : ℝ) (ρ : State d) (i : Fin estimates) (z : Record indices fingerprints)
    (total : ∀ τ, Quantum.law (A.repair i c g z) τ false = 0) :
    (Quantum.law (Quantum.measure (A.read c g)) (A.prepared ρ i) z).toReal *
      eventProb (((Quantum.law (A.repair i c g z) (A.repairedInput ρ i c g z)).map
        (fun ok => some (i,g,z,ok))).bind fun o =>
          (first A (A.advance ⟨true,ρ⟩ c o)).map (o.map Prod.fst, ·))
        (fun p => a < |v p.1-v p.2|) =
      score (far A.estimate v a (some i))
        (branchOperator (A.repair i c g z) true
          (push (damage A.lookahead (A.read c g) z).op
            (Quantum.posterior A.estimate ρ (some i)).density)) := by
  rw [PMF.bind_map,OwfCommit.SourceRootReadout.eventProb_bind,Fintype.sum_bool,
    total,ENNReal.toReal_zero,zero_mul,add_zero,Function.comp_apply,
    OwfCommit.V19HeavySourceEstimate.FixedSeed.eventProb_map]
  change _ * (_ * eventProb (Quantum.law A.estimate
    (Quantum.posterior (A.repair i c g z) (A.repairedInput ρ i c g z) true))
    (fun y => a < |v (some i)-v y|)) = _
  rw [event_law,weighted,← score_scale,← V19EstimateProofLaw.branch_scale,weighted_read]
  rfl

variable {n : ℕ} (installed : ∀ i z,
  A.repair i c g z = sourceRepair A v (η n/2) n i c g z)

include live installed in
theorem repaired (ρ : State d) :
    eventProb (repairedPairSeed A ⟨true,ρ⟩ c g) (fun p => η n < |v p.1-v p.2|) =
      ∑ x, (Quantum.law A.estimate ρ x).toReal *
        score (combined A.estimate A.lookahead (A.read c g) v n x)
          (load A.estimate (Quantum.posterior A.estimate ρ x).density) := by
  rw [repairedPairSeed,drawSeed,PMF.bind_bind,OwfCommit.SourceRootReadout.eventProb_bind]
  apply Finset.sum_congr rfl
  intro x _
  change (Quantum.law A.estimate ρ x).toReal * _ = _
  cases x with
  | none => rw [live,ENNReal.toReal_zero,zero_mul,zero_mul]
  | some i =>
    rw [OwfCommit.V19HeavySourceEstimate.FixedSeed.afterFirst,PMF.bind_bind,
      OwfCommit.SourceRootReadout.eventProb_bind,combined_score]
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro z _
    have total : ∀ τ, Quantum.law (A.repair i c g z) τ false = 0 := by
      rw [installed]
      exact sourceRepair_total A v _ n i c g z
    refine (observed_branch A v c g (η n) ρ i z total).trans ?_
    rw [installed]
    rfl

end
end OwfCommit.V19RepairProofLaw
