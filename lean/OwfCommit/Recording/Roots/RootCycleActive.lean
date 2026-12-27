import OwfCommit.Recording.Roots.RootRepairGate
import OwfCommit.Recording.Roots.RootCoarseRead
import OwfCommit.Recording.Roots.RootCycleBound

/-! Identify the active-slot root score with the fixed-seed finite CMSZ
experiment, including candidate, failure and outside measurement bins. -/
namespace OwfCommit.RootCycleActive

open ClassicalInteraction Matrix ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder HeavySourceEstimate.FixedSeed
open RootRepairGate HeavySourceRepairLaw
open PublicRepairSchedule (η δ cycle)
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.RootRepairGate.asProjection OwfCommit.RootRepairGate.asProjection_op
  OwfCommit.RootRepairGate.localRead_projector from OwfCommit.Recording.Roots.RootRepairGate
open private OwfCommit.RootCycleBound.weighted_posterior from OwfCommit.Recording.Roots.RootCycleBound
open private OwfCommit.GroupedRepair.prob from OwfCommit.Recording.GroupedRepair

variable {d eCount : ℕ} {A Ω : Type} [Fintype A] [DecidableEq A]
  (J : Instrument (Option A) d) (estimate : Ω → Instrument (Option (Fin eCount)) d) (S : Finset A)

private abbrev m := d * InstrumentDilation.workspace J
local notation "U" => (TrialDilation.forward J)
local notation "read" => (localRead J id)

variable (ω : Ω) (raw : Option (Fin eCount) → ℝ) (N : ℕ)

/-- The analytic experiment uses the very same active estimator and the
coarse read of the actual root, at one fixed slot and seed. -/
def kernel := RootCoarseRead.operations S (activeEstimate J estimate ω) U read raw N

theorem kernel_read : (kernel J estimate S ω raw N).read 0 0 = RootCoarseRead.encode S ∘ read :=
  RootCoarseRead.read_eq S (activeEstimate J estimate ω) U read raw N

private theorem kernel_estimate : (kernel J estimate S ω raw N).estimate = activeEstimate J estimate ω := rfl

private theorem kernel_lookahead : (kernel J estimate S ω raw N).lookahead = U := rfl

/-- The physical finite callback on the active register. -/
abbrev fix (e : Option (Fin eCount)) (M : Operator (m J)) : Instrument Unit (m J) :=
  workingRepair J estimate raw (η N/2) N ω e (OwfCommit.RootRepairGate.asProjection M)

variable (guess : Instrument Bool (m J))

/-- Count every estimator label and then its actual, grouped measurement
and repair result, with the original unnormalized branch weights. -/
def groupedScore (ρ : State (m J)) : ℝ :=
  ∑ e : Option (Fin eCount), GroupedRepair.score U
    (GroupedRepair.group (RecorderRepairCost.keep S) ∘ read) (fix J estimate ω raw N e) guess
    ((activeEstimate J estimate ω).branch e (unitReference ρ.density))

set_option maxHeartbeats 600000 in
private theorem encoded_fix (e : Fin eCount) (z : RootCoarseRead.Bin S) {r : ℕ}
    (ρ : JointOperator (m J) r) :
    ((fix J estimate ω raw N (some e))
        (GroupedRepair.projector U (RootCoarseRead.encode S ∘ read) z)).branch () ρ =
      ((kernel J estimate S ω raw N).repair e 0 0 z).branch true ρ := by
  let P := UniformEstimateRepair.damage U (localRead J (RootCoarseRead.encode S)) z
  have projector : P.op = GroupedRepair.projector U (RootCoarseRead.encode S ∘ read) z :=
    OwfCommit.RootRepairGate.localRead_projector J (RootCoarseRead.encode S) z
  have repairEq := RootCoarseRead.repair_gate S (activeEstimate J estimate ω) U read raw N e z
  change ((kernel J estimate S ω raw N).repair e 0 0 z) = _ at repairEq
  rw [repairEq]
  change (workingRepair J estimate raw (η N/2) N ω (some e)
    (OwfCommit.RootRepairGate.asProjection (GroupedRepair.projector U (RootCoarseRead.encode S ∘ read) z))).branch () ρ = _
  rw [← projector,OwfCommit.RootRepairGate.asProjection_op]
  rfl

set_option maxHeartbeats 1100000 in
/-- The actual grouped root score is exactly the fixed-seed repair
score. The impossible empty estimator label contributes zero. -/
theorem groupedScore_eq (ρ : State (m J))
    (total : ∀ σ, Quantum.law (activeEstimate J estimate ω) σ none = 0) :
    groupedScore J estimate S ω raw N guess ρ =
      RootCycleBound.repairedScore (kernel J estimate S ω raw N) 0 0 guess (unitReference ρ.density) := by
  have zeroEstimate : (activeEstimate J estimate ω).branch none (unitReference ρ.density) = 0 := by
    rw [← OwfCommit.RootCycleBound.weighted_posterior, total, ENNReal.toReal_zero, zero_smul]
  unfold groupedScore RootCycleBound.repairedScore
  rw [Fintype.sum_option,zeroEstimate]
  have zeroScore : GroupedRepair.score U (GroupedRepair.group (RecorderRepairCost.keep S) ∘ read)
      (fix J estimate ω raw N none) guess (0 : JointOperator (m J) 1) = 0 := by
    simp only [GroupedRepair.score,GroupedRepair.repaired,InstrumentComposition.branch_zero,
      OwfCommit.GroupedRepair.prob,Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero]
  rw [zeroScore,zero_add]
  apply Finset.sum_congr rfl
  intro e _
  rw [RootCoarseRead.score_eq S U read (fix J estimate ω raw N (some e)) guess]
  simp only [GroupedRepair.score,GroupedRepair.repaired,OwfCommit.GroupedRepair.prob,
    RecorderRepairCost.success,kernel_read,kernel_estimate,kernel_lookahead]
  apply Finset.sum_congr rfl
  intro z _
  rw [encoded_fix J estimate S ω raw N]

local notation "R" => (kernel J estimate S ω raw N)
local notation "value" => (fun e : Option (Fin eCount) => 2*raw e-1/2)

set_option maxHeartbeats 900000 in
/-- The physically installed, normalized active root cycle obeys the
scheduled allowance, with the exact candidate count and two extra bins. -/
theorem active_cycle (positive : 0 < N) (ρ : State (m J))
    (calibrated : RootCycleBound.Calibrated R guess value)
    (range : ∀ e, value e ∈ Set.Icc (-(1/2) : ℝ) (3/2))
    (total : ∀ σ, Quantum.law (activeEstimate J estimate ω) σ none = 0)
    (injective : Function.Injective (fun e => raw (some e)))
    (repeat_bound : ∀ σ, eventProb (terminalPair R ⟨true,σ⟩)
      (fun a => η N/2 < |raw a.1-raw a.2|) ≤ δ N)
    (analytic : UniformEstimateActiveCMSZ.AnalyticRepair N) :
    RecorderRepairCost.success guess (unitReference ρ.density) - groupedScore J estimate S ω raw N guess ρ ≤
      cycle (S.card+2) N := by
  rw [groupedScore_eq J estimate S ω raw N guess ρ total]
  have bound := RootCycleBound.cmsz_repairedScore_le R 0 0 guess value raw (fun _ => rfl)
    calibrated range total injective N positive repeat_bound (RootCoarseRead.repair_eq S _ U read raw N)
    analytic ρ
  rw [show Fintype.card (Record (S.card+1) 1) = S.card+2 from RootCoarseRead.bin_card S] at bound
  simpa only [Nat.cast_add,Nat.cast_ofNat] using bound

end
end OwfCommit.RootCycleActive
