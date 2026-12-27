import OwfCommit.Recording.Roots.RootScheduledSetup
import OwfCommit.Recording.Roots.RootCycleActive

/-! Calibrate the analytic active-slot experiment to the actual fair
guess and the scheduled finite root estimator at a reached mask. -/
namespace OwfCommit.RootNativeCycle

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder HeavySourceRepairLaw SourceRepairCost
open PublicHashKey RootScheduledSetup HeavyWorkspaceSender
open PublicRepairSchedule (η δ cycle)
open scoped Classical
noncomputable section

open private OwfCommit.RootCoverage.cut from OwfCommit.Recording.Roots.RootCoverage
open private OwfCommit.RootTerminalEstimate.dilation OwfCommit.RootTerminalEstimate.value_raw
  from OwfCommit.Recording.Roots.RootTerminalEstimate
open private OwfCommit.HeavyInstalledEstimate.terminal_lift from OwfCommit.Recording.HeavySources.InstalledEstimate
open private OwfCommit.UniformEstimateActiveCMSZ.rawValue_inj from OwfCommit.Recording.Estimates.UniformEstimateActiveCMSZ
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.RootRepairBound.trace_unitReference_mul from OwfCommit.Recording.Roots.RootRepairBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : Parameters I f n h sign k)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev R := ExchangeGrammar.rule I.wire f
private abbrev Comp := Fin ((A (I := I) (f := f)).componentsPred n + 1)
private abbrev Rep := Fin ((A (I := I) (f := f)).repetitionsPred n + 1)

variable (c : Comp (I := I) (f := f) (n := n)) (j : Rep (I := I) (f := f) (n := n))
  (t : Transcript) (mask : Message) (ctrl : G.circuit.Control)

local notation "i" => (MarkedDecomposition.componentCopies (A (I := I) (f := f)) n c j)
local notation "mode" => (CommonPhysicalRoot.select I f G.circuit n i t mask ctrl)
local notation "J" => (G.trial mode)
local notation "L" => (RootRepairGate.working J)
local notation "smallGuess" => (GuessEffect.guessingInstrument (C := G.circuit) I f n
  (R (I := I) (f := f)) sign h c i t mask ctrl)

/-- The original fair guess acts only on the sender, leaving the active
root workspace untouched. -/
def guess : Instrument Bool (L).dim := instrument L smallGuess

theorem guess_score (ρ : Operator (L).dim) :
    RecorderRepairCost.success (guess G c j t mask ctrl) (unitReference ρ) =
      RecorderRepairCost.success smallGuess (unitReference ((L).reduce ρ)) := by
  have score {m : ℕ} (B : Instrument Bool m) (σ : Operator m) :
      RecorderRepairCost.success B (unitReference σ) = (branchOperator B true σ).trace.re :=
    congrArg Complex.re ((congrArg Matrix.trace (unitReference_branch B true σ)).trans
      (OwfCommit.SourceRootReadout.trace_unitReference _))
  calc
    _ = (branchOperator (instrument L smallGuess) true ρ).trace.re := score _ _
    _ = (branchOperator smallGuess true ((L).reduce ρ)).trace.re :=
      congrArg Complex.re (((L).reduce_trace (branchOperator (instrument L smallGuess) true ρ)).symm.trans
        (congrArg Matrix.trace (reduce_branch L smallGuess true ρ)))
    _ = _ := (score _ _).symm

variable (b : ℕ) (S : Finset (Bits (F.width n)))
local notation "N" => (G.precision b)
local notation "E" => (G.estimate b mode)
local notation "raw" => (G.raw b)
local notation "p" => (UniformEstimateCutoff.pairs N)
local notation "K" => (RootCycleActive.kernel J E S () raw N)

private theorem est_total (ρ : State (L).dim) :
    Quantum.law (RootRepairGate.activeEstimate J E ()) ρ none = 0 := by
  change Quantum.law (instrument L (E ())) ρ none = 0
  rw [HeavyWorkspaceContinuation.law_lift]
  exact RootTerminalEstimate.total I f G.circuit n h sign N mode ((L).reducedState ρ)

set_option maxHeartbeats 550000 in
private theorem calibrated
    (seen : (t,mask,ctrl) ∈ CommonPhysicalRoot.masks G.circuit (A (I := I) (f := f)) n
      (R (I := I) (f := f)) (OwfCommit.RootCoverage.cut I f n i)) :
    RootCycleBound.Calibrated K (guess G c j t mask ctrl) (fun e => 2*raw e-1/2) := by
  intro ρ
  change State (L).dim at ρ
  let value := fun e : RootTerminalEstimate.Label N => 2*raw e-1/2
  change expectation (Quantum.law (instrument L (E ())) ρ) value = _
  have decode : (fun e : RootTerminalEstimate.Label N => 2*raw e-1/2) = HeavySourceEstimate.value p :=
    funext fun e => (OwfCommit.RootTerminalEstimate.value_raw N e).symm
  have unbiased := RootTerminalEstimate.unbiased_at I f G.circuit n h sign N i t mask ctrl seen ((L).reducedState ρ)
  have chosen : HeavyInstalledEstimate.component I f n i = c :=
    HeavyInstalledEstimate.component_scheduled I f n c j
  change expectation (Quantum.law (E ()) ((L).reducedState ρ)) (HeavySourceEstimate.value p) =
    CompilerTarget.OpeningHybrid.born (GuessEffect.binaryEffect (C := G.circuit) I f n
      (R (I := I) (f := f)) sign h (HeavyInstalledEstimate.component I f n i) i t mask ctrl)
      ((L).reduce ρ.density) at unbiased
  rw [chosen] at unbiased
  have guessBorn := (NativeGuessRepair.native_score (C := G.circuit) I f n (R (I := I) (f := f)) sign h c i t mask ctrl
    (unitReference ((L).reduce ρ.density))).trans
      (congrArg Complex.re (OwfCommit.RootRepairBound.trace_unitReference_mul _ ((L).reduce ρ.density)))
  calc
    _ = expectation (Quantum.law (E ()) ((L).reducedState ρ)) value :=
      congrArg (fun μ => expectation μ value) (HeavyWorkspaceContinuation.law_lift L (E ()) ρ)
    _ = expectation (Quantum.law (E ()) ((L).reducedState ρ)) (HeavySourceEstimate.value p) :=
      congrArg (expectation (Quantum.law (E ()) ((L).reducedState ρ))) decode
    _ = _ := unbiased.trans (guessBorn.symm.trans (guess_score G c j t mask ctrl ρ.density).symm)

set_option maxHeartbeats 700000 in
private theorem repeat_bound (analysis : FiniteGateCompiler.RepeatBound) (ρ : State (L).dim) :
    eventProb (terminalPair K ⟨true,ρ⟩) (fun a => η N/2 < |raw a.1-raw a.2|) ≤ δ N := by
  let bad := fun a : RootTerminalEstimate.Label N × RootTerminalEstimate.Label N =>
    η N/2 < |raw a.1-raw a.2|
  have lifted := OwfCommit.HeavyInstalledEstimate.terminal_lift L (E ()) K rfl ρ
    (RootTerminalEstimate.total I f G.circuit n h sign N mode ((L).reducedState ρ))
  have bound : eventProb (HeavyInstalledEstimate.repeatLaw (E ()) ((L).reducedState ρ)) bad ≤ δ N :=
    (analysis (OwfCommit.RootTerminalEstimate.dilation I f G.circuit n h sign mode)
      N (G.positive b) ((L).reducedState ρ)).trans (UniformEstimateCutoff.total N (G.positive b))
  exact (congrArg (fun μ => eventProb μ bad) lifted).le.trans bound

set_option maxHeartbeats 1000000 in
/-- At a reached mask, the actual scheduled, normalized root cycle
satisfies the candidate-dependent CMSZ bound. -/
theorem active_cycle
    (seen : (t,mask,ctrl) ∈ CommonPhysicalRoot.masks G.circuit (A (I := I) (f := f)) n
      (R (I := I) (f := f)) (OwfCommit.RootCoverage.cut I f n i))
    (analysis : FiniteGateCompiler.Estimates) (ρ : State (L).dim) :
    RecorderRepairCost.success (guess G c j t mask ctrl) (unitReference ρ.density) -
      RootCycleActive.groupedScore J E S () raw N (guess G c j t mask ctrl) ρ ≤
      cycle (S.card+2) N :=
  RootCycleActive.active_cycle J E S () raw N (guess G c j t mask ctrl) (G.positive b) ρ
    (calibrated G c j t mask ctrl b S seen)
    (fun e => by
      change 2*raw e-1/2 ∈ Set.Icc (-(1/2) : ℝ) (3/2)
      rw [← OwfCommit.RootTerminalEstimate.value_raw N e]
      exact HeavySourceEstimate.value_range p e)
    (est_total G c j t mask ctrl b) (OwfCommit.UniformEstimateActiveCMSZ.rawValue_inj p)
    (repeat_bound G c j t mask ctrl b S analysis.repeated) (analysis.repair N (G.positive b))

end
end OwfCommit.RootNativeCycle
