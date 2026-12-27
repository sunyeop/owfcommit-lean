import OwfCommit.Recording.Estimates.UniformEstimateActiveCMSZ
import OwfCommit.Recording.Roots.CommonRootReachSource
import OwfCommit.Recording.Roots.RootCoarseRead
import OwfCommit.Recording.Roots.RootCycleBoundScale

/-! Compare the two actual estimates of a grouped root cycle. All
probabilities use the original branch weights, including zero-mass bins. -/
namespace OwfCommit.RootCycleBound

open ClassicalInteraction ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder SourceRepairCost
open HeavySourceRepairLaw HeavySourceEstimate.FixedSeed
open PublicRepairSchedule (η δ failure cycle)
open scoped Classical ENNReal ComplexOrder
noncomputable section

open private OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst from OwfCommit.Recording.HeavySources.SourceEstimate
open private OwfCommit.CommonRootReachSource.recovered_density from OwfCommit.Recording.Roots.CommonRootReachSource
open private OwfCommit.GroupedRepair.prob from OwfCommit.Recording.GroupedRepair

variable {d sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)
  (slot : Fin padded) (seed : Fin seeds)

private theorem paired_first (s : Memory d) :
    (repairedPairSeed R s slot seed).map Prod.fst = first R s := by
  simp only [repairedPairSeed,PMF.map_bind,PMF.map_comp,Function.comp_def]
  have constant (o : Outcome estimates seeds indices fingerprints) :
      (first R (R.advance s slot o)).map (fun _ => o.map Prod.fst) =
        PMF.pure (o.map Prod.fst) := PMF.map_const _ _
  simp only [constant]
  change (drawSeed R s slot seed).bind (fun o => PMF.pure (o.map Prod.fst)) = _
  rw [drawSeed,PMF.bind_bind]
  calc
    _ = (first R s).bind PMF.pure := by
      apply congrArg ((first R s).bind)
      funext e
      cases e <;> simp [OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst,PMF.bind_map,Function.comp_def,
        PMF.bind_const]
    _ = _ := PMF.bind_pure _

private theorem paired_second (s : Memory d) :
    (repairedPairSeed R s slot seed).map Prod.snd =
      (drawSeed R s slot seed).bind (fun o => first R (R.advance s slot o)) := by
  simp only [repairedPairSeed,PMF.map_bind,PMF.map_comp,Function.comp_def]
  exact congrArg ((drawSeed R s slot seed).bind)
    (funext fun o => PMF.map_id (first R (R.advance s slot o)))

private theorem unit_smul (x : ℝ) (B : Operator d) :
    unitReference (x • B) = x • unitReference B := by
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  rfl

private theorem success_smul (G : Instrument Bool d) (x : ℝ) (B : JointOperator d 1) :
    RecorderRepairCost.success G (x • B) = x * RecorderRepairCost.success G B := by
  simp [RecorderRepairCost.success,InstrumentComposition.branch_smul, Matrix.trace_smul,Complex.real_smul]

private theorem weighted_posterior {X : Type} [Fintype X] (M : Instrument X d) (ρ : State d) (x : X) :
    (Quantum.law M ρ x).toReal • unitReference (Quantum.posterior M ρ x).density =
      M.branch x (unitReference ρ.density) := by
  rw [← unit_smul, Quantum.posterior_weight, unitReference_branch]
  rfl

private theorem weighted_coarse (ρ : State d) (e : Fin estimates) (z : Record indices fingerprints) :
    (Quantum.law (Quantum.measure (R.read slot seed)) (R.prepared ρ e) z).toReal •
      unitReference (R.repairedInput ρ e slot seed z).density =
      (GroupedRepair.measure R.lookahead (R.read slot seed)).branch z
        (unitReference (Quantum.posterior R.estimate ρ (some e)).density) := by
  rw [← unit_smul,OwfCommit.CommonRootReachSource.recovered_density R ρ e slot seed z,
    unitReference_branch]
  change unitReference (_ * _ * _) = unitReference (∑ _ : Fin 1, _)
  rw [Fintype.sum_unique]
  rfl

/-- The grouped measurement uses a single coarse record, then its own
actual repair and the original guessing instrument. -/
def repairedScore (G : Instrument Bool d) (B : JointOperator d 1) : ℝ :=
  ∑ e : Fin estimates, ∑ z : Record indices fingerprints,
    RecorderRepairCost.success G ((R.repair e slot seed z).branch true
      ((GroupedRepair.measure R.lookahead (R.read slot seed)).branch z
        (R.estimate.branch (some e) B)))

private theorem score_weight (G : Instrument Bool d) (ρ : State d) (e : Fin estimates)
    (z : Record indices fingerprints) :
    (Quantum.law R.estimate ρ (some e)).toReal *
      ((Quantum.law (Quantum.measure (R.read slot seed)) (R.prepared ρ e) z).toReal *
        ((Quantum.law (R.repair e slot seed z) (R.repairedInput ρ e slot seed z) true).toReal *
          RecorderRepairCost.success G
            (unitReference (Quantum.posterior (R.repair e slot seed z)
              (R.repairedInput ρ e slot seed z) true).density))) =
      RecorderRepairCost.success G ((R.repair e slot seed z).branch true
        ((GroupedRepair.measure R.lookahead (R.read slot seed)).branch z
          (R.estimate.branch (some e) (unitReference ρ.density)))) := by
  rw [← success_smul,weighted_posterior]
  rw [← success_smul,← InstrumentComposition.branch_smul,weighted_coarse]
  rw [← success_smul,← InstrumentComposition.branch_smul,← InstrumentComposition.branch_smul,
    weighted_posterior]

variable (G : Instrument Bool d) (value : Option (Fin estimates) → ℝ)

/-- Calibration is to the original guess on every normalized state,
including the states left by an observed grouped repair. -/
def Calibrated : Prop :=
  ∀ ρ : State d, expectation (Quantum.law R.estimate ρ) value =
    RecorderRepairCost.success G (unitReference ρ.density)

private theorem after_expectation (calibrated : Calibrated R G value)
    (repair_total : ∀ e z ρ, Quantum.law (R.repair e slot seed z) ρ false = 0)
    (ρ : State d) (e : Fin estimates) :
    expectation
      ((OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst R ⟨true,ρ⟩ slot seed (some e)).bind
        (fun out => first R (R.advance ⟨true,ρ⟩ slot out))) value =
      ∑ z : Record indices fingerprints,
        (Quantum.law (Quantum.measure (R.read slot seed)) (R.prepared ρ e) z).toReal *
          ((Quantum.law (R.repair e slot seed z) (R.repairedInput ρ e slot seed z) true).toReal *
            RecorderRepairCost.success G (unitReference (Quantum.posterior (R.repair e slot seed z)
              (R.repairedInput ρ e slot seed z) true).density)) := by
  simp only [OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst,PMF.bind_bind,PMF.bind_map,
    expectation_bind]
  unfold expectation
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  change (∑ ok : Bool, (Quantum.law (R.repair e slot seed z)
      (R.repairedInput ρ e slot seed z) ok).toReal *
      expectation (first R (R.advance ⟨true,ρ⟩ slot (some (e,seed,z,ok)))) value) = _
  rw [Fintype.sum_bool, repair_total, ENNReal.toReal_zero, zero_mul, add_zero]
  exact congrArg (fun x => (Quantum.law (R.repair e slot seed z) (R.repairedInput ρ e slot seed z) true).toReal * x)
    (calibrated (Quantum.posterior (R.repair e slot seed z) (R.repairedInput ρ e slot seed z) true))

set_option maxHeartbeats 1000000 in
theorem second_mean (calibrated : Calibrated R G value)
    (estimate_total : ∀ ρ, Quantum.law R.estimate ρ none = 0)
    (repair_total : ∀ e z ρ, Quantum.law (R.repair e slot seed z) ρ false = 0)
    (ρ : State d) :
    expectation ((repairedPairSeed R ⟨true,ρ⟩ slot seed).map Prod.snd) value =
      repairedScore R slot seed G (unitReference ρ.density) := by
  rw [paired_second R slot seed,drawSeed,PMF.bind_bind,expectation_bind]
  change (∑ a : Option (Fin estimates), (Quantum.law R.estimate ρ a).toReal *
    expectation ((OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst R ⟨true,ρ⟩ slot seed a).bind
      (fun o => first R (R.advance ⟨true,ρ⟩ slot o))) value) = _
  rw [Fintype.sum_option,estimate_total,ENNReal.toReal_zero,zero_mul,zero_add]
  unfold repairedScore
  apply Finset.sum_congr rfl
  intro e _
  rw [after_expectation R slot seed G value calibrated repair_total ρ e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => score_weight R slot seed G ρ e z

/-- The only analytic input is the discrepancy probability of the two
actual estimates in the fixed-seed finite projective experiment. -/
theorem repairedScore_le (calibrated : Calibrated R G value)
    (range : ∀ e, value e ∈ Set.Icc (-(1/2) : ℝ) (3/2))
    (estimate_total : ∀ ρ, Quantum.law R.estimate ρ none = 0)
    (repair_total : ∀ e z ρ, Quantum.law (R.repair e slot seed z) ρ false = 0)
    (N : ℕ) (ρ : State d)
    (tail : eventProb (repairedPairSeed R ⟨true,ρ⟩ slot seed)
      (fun a => 2*η N < |value a.1-value a.2|) ≤
        failure (Fintype.card (Record indices fingerprints)) N) :
    RecorderRepairCost.success G (unitReference ρ.density) -
      repairedScore R slot seed G (unitReference ρ.density) ≤
        cycle (Fintype.card (Record indices fingerprints)) N := by
  have bound := estimateDifference_le (repairedPairSeed R ⟨true,ρ⟩ slot seed) value range
    (show 0 ≤ 2*η N by unfold η; positivity) tail
  rw [paired_first R slot seed,second_mean R slot seed G value calibrated estimate_total repair_total] at bound
  change expectation (Quantum.law R.estimate ρ) value - _ ≤ _ at bound
  rwa [calibrated ρ] at bound

/-- Reuse the analytic CMSZ theorem for the concrete bounded repair. Its
smaller threshold also controls the discrepancy with the root allowance. -/
theorem cmsz_repairedScore_le (raw : Option (Fin estimates) → ℝ)
    (affine : ∀ e, value e = 2*raw e-1/2)
    (calibrated : Calibrated R G value)
    (range : ∀ e, value e ∈ Set.Icc (-(1/2) : ℝ) (3/2))
    (estimate_total : ∀ ρ, Quantum.law R.estimate ρ none = 0)
    (injective : Function.Injective (fun e => raw (some e)))
    (N : ℕ) (positive : 0 < N)
    (repeat_bound : ∀ ρ, eventProb (terminalPair R ⟨true,ρ⟩)
      (fun a => η N/2 < |raw a.1-raw a.2|) ≤ δ N)
    (installed : ∀ e z, R.repair e slot seed z =
      UniformEstimateRepair.sourceRepair R raw (η N/2) N e slot seed z)
    (analytic : UniformEstimateActiveCMSZ.AnalyticRepair N) (ρ : State d) :
    RecorderRepairCost.success G (unitReference ρ.density) -
      repairedScore R slot seed G (unitReference ρ.density) ≤
        cycle (Fintype.card (Record indices fingerprints)) N := by
  refine repairedScore_le R slot seed G value calibrated range estimate_total ?_ N ρ ?_
  · intro e z σ
    rw [installed]
    exact UniformEstimateRepair.sourceRepair_total R raw (η N/2) N e slot seed z σ
  · have tail := analytic R raw slot seed positive injective estimate_total repeat_bound installed ρ
    have event (a : Option (Fin estimates) × Option (Fin estimates)) :
        (2*η N < |value a.1-value a.2|) = (η N < |raw a.1-raw a.2|) := by
      rw [affine,affine,show 2*raw a.1-1/2-(2*raw a.2-1/2) = 2*(raw a.1-raw a.2) by ring,
        abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact propext (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2))
    simp_rw [event]
    exact tail

section Program

open RecorderRepairCost

variable {C Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A] {m count : ℕ}
  {P : C → Plan Ω (Option (Fin count)) A m} (program : Program P)
  (S : C → Ω → Finset A) (c : C) (ω : Ω) (N : ℕ)

local notation "M" => (Plan.estimate (P c) ω)
local notation "guess" => (program.guess c ω)
local notation "gate" => (program.gate c ω)
local notation "read" => (program.read c ω)
local notation "binRead" => (RootCoarseRead.encode (S c ω) ∘ read)
local notation "R₀" => (RootCoarseRead.operations (S c ω) M gate read)

/-- Match the repair on the selected coarse projector. A trailing private
permutation may be accounted for by preservation of the original guess. -/
def RepairMatches (raw : Option (Fin count) → ℝ) : Prop :=
  ∀ (e : Fin count) (z : RootCoarseRead.Bin (S c ω)) (B : JointOperator m 1),
    success guess (((R₀ raw N).repair e 0 0 z).branch true B) =
      success guess ((program.fix c ω (some e) (GroupedRepair.projector gate binRead z)).branch () B)

set_option maxHeartbeats 1000000 in
private theorem repairedScore_eq_grouped (raw : Option (Fin count) → ℝ)
    (estimate_total : ∀ ρ, Quantum.law M ρ none = 0)
    (wiring : RepairMatches program S c ω N raw) (ρ : State m) :
    repairedScore (R₀ raw N) 0 0 guess (unitReference ρ.density) =
      groupedSuccess program S c ω (unitReference ρ.density) := by
  let B := unitReference ρ.density
  have absent : (M).branch none B = 0 := by
    rw [← weighted_posterior M ρ none,estimate_total,ENNReal.toReal_zero,zero_smul]
  have zero : GroupedRepair.score gate (GroupedRepair.group (keep (S c ω)) ∘ read)
      (program.fix c ω none) guess (0 : JointOperator m 1) = 0 := by
    simp [GroupedRepair.score,GroupedRepair.repaired,OwfCommit.GroupedRepair.prob]
  unfold groupedSuccess
  rw [Fintype.sum_option,absent,zero,zero_add]
  unfold repairedScore
  apply Finset.sum_congr rfl
  intro e _
  rw [RootCoarseRead.score_eq (S c ω) gate read (program.fix c ω (some e)) guess
    ((M).branch (some e) B)]
  unfold GroupedRepair.score
  apply Finset.sum_congr rfl
  intro z _
  rw [show (R₀ raw N).lookahead = gate from rfl, RootCoarseRead.read_eq]
  exact wiring e z _

/-- The local data for the finite root-cycle estimate. The repair match is
an equality of scores for an individual observed projector. -/
structure Inputs where
  raw : Option (Fin count) → ℝ
  value : Option (Fin count) → ℝ
  affine : ∀ e, value e = 2*raw e-1/2
  calibrated : ∀ ρ : State m,
    expectation (Quantum.law M ρ) value = success guess (unitReference ρ.density)
  range : ∀ e, value e ∈ Set.Icc (-(1/2) : ℝ) (3/2)
  total : ∀ ρ, Quantum.law M ρ none = 0
  injective : Function.Injective (fun e => raw (some e))
  repeat_bound : ∀ ρ, eventProb (terminalPair (R₀ raw N) ⟨true,ρ⟩)
    (fun a => η N/2 < |raw a.1-raw a.2|) ≤ δ N
  repair : RepairMatches program S c ω N raw

set_option maxHeartbeats 1000000 in
/-- The grouped part of a single physical cycle is charged at the number of
candidates plus failure and complement. The input keeps its original mass. -/
theorem grouped_le (inputs : Inputs program S c ω N) (positive : 0 < N)
    (analytic : UniformEstimateActiveCMSZ.AnalyticRepair N)
    {r : ℕ} (ρ : JointOperator m r) (psd : ρ.PosSemidef) :
    success guess ρ - groupedSuccess program S c ω ρ ≤
      cycle ((S c ω).card+2) N * ρ.trace.re := by
  apply RootCycleBoundScale.grouped_le_of_state program S c ω _ _ ρ psd
  intro σ
  rw [← repairedScore_eq_grouped program S c ω N inputs.raw inputs.total inputs.repair σ]
  have h := cmsz_repairedScore_le (R₀ inputs.raw N) 0 0 guess inputs.value inputs.raw inputs.affine
    inputs.calibrated inputs.range inputs.total inputs.injective N positive inputs.repeat_bound
    (RootCoarseRead.repair_eq (S c ω) M gate read inputs.raw N) analytic σ
  simpa only [RootCoarseRead.bin_card,Nat.cast_add,Nat.cast_ofNat] using h

/-- A single actual root cycle spends the finite CMSZ grouped rate plus its
actual outside-string mass. The genuine failure stays in the kept bins. -/
theorem cycle_le (inputs : Inputs program S c ω N) (positive : 0 < N)
    (analytic : UniformEstimateActiveCMSZ.AnalyticRepair N)
    {r : ℕ} (ρ : JointOperator m r) (psd : ρ.PosSemidef) :
    success guess ρ - ∑ z : Option (Fin count) × Option A, success guess (((P c).cycle ω).branch z ρ) ≤
      cycle ((S c ω).card+2) N * ρ.trace.re + cycleOutside (P c) (S c ω) ω ρ :=
  RootCycleBoundScale.cycle_le_of_grouped program S c ω _ ρ psd
    (grouped_le program S c ω N inputs positive analytic ρ psd)

end Program

end
end OwfCommit.RootCycleBound
