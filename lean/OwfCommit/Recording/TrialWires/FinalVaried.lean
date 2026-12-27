import OwfCommit.Recording.TrialWires.FinalSingleton
import OwfCommit.Recording.TrialWires.FinalRepair
import OwfCommit.Recording.TrialWires.FinalFamily

/-! Checked endpoint on a singleton environment with separately
realized measurements for each sampled slot. -/
namespace OwfCommit.TrialWireFinalVaried

open ClassicalInteraction Matrix RepairOperation PublicHashKey
open RecorderControllerSetup (installed)
open CandidateCheck (checkedSlot localWitness Works)
open TrialSubspace.Bank (Factors up label active slotRepair)
open SourceStopExecution.Recorder (Record)
open NativeIHSource InteractiveHashing
open HeavyFreshTrial (Opened)
open HeavyValidOpenings (accepted index image)
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 590000
set_option Elab.async false
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  UniformEstimateRepair.repair UniformEstimateCutoff.pairs RepairOperation.ipull
  TrialSubspace.Bank.Factors TrialWireFinalFamily.Calibrated
  HeavyInstalledEstimate.estimateAt HeavySourceEstimate.estimator
  UniformEstimateRepair.damage HeavyWorkspaceSender.instrument

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Idx" => ProtectedMiss.indicesAt n
local notation "Sites" => ProtectedMiss.sitesAt I f n
local notation "Fp" => (TreeSourceExtraction.fingerprints (d n) b)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (q : CHVWireOracle.Coordinate (installed G b).circuit)
  (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n)))

local notation "P" => OperationalPooledCHV.program X c j ctx
local notation "i" => (MarkedDecomposition.componentCopies S n c j)
local notation "J" => RecorderControllerNative.trial G b i q.1 q.2
local notation "L" => RecorderControllerNative.slot G b i q.1 q.2
local notation "solo" => PMF.pure (0 : Fin 1)
local notation "K" => checkedSlot G b c j solo 0 p τ q
local instance : Nonempty (Fin (Fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < Seeds; positivity⟩⟩

open MeasuredProgramPlan (eval)
open TrialWireFinalWire (bank)
open TrialWireFinalLabels (raw_label read_label answer_label)
open TrialWireFinalController (Pair program)
open TrialWireFinalFamily (Calibrated verified)
open TrialWireFinalRead (slice)
open TrialWireFinalSingleton (pick pick_eq sameRepair)
open TrialSubspace (duration source sourceAccept)
open CandidateCheck (checkedRead fullAnswer)

local notation "count" => UniformEstimateCutoff.pairs (G.precision b)
local notation "test" => sourceAccept count (G.precision b)
local notation "original" => ResponseSamplerLabel.read I f n b
local notation "selected" => checkedRead G b c j p τ
local notation "outcome" => fullAnswer G b c j p τ target

variable {v k : ℕ}

theorem singleton (A : Build (Q).T (Q).padded (Q).estimates Seeds v k)
    (C : Pair Idx (2^b) v k n (Q).estimates (Q).padded Seeds)
    (e : Fin G.circuit.memory ↪ Fin (2^v))
    (fit : A.Fits)
    (meter : ∀ B, RecorderControllerSetup.inner G (slice e) (eval A.estimate A.estimateTime [] B) =
      ipull ((X).estimate i q.1 q.2) (fun y => RecorderControllerSetup.inner G (slice e) (B y)))
    (clock : A.operationTime = duration C.fuel)
    (used : ∀ y r s, A.operation y r s = (source (C.first y r s).plan C.fuel).plan)
    (fuel : C.fuel = G.precision b)
    (endSlot : ∃ y r s, C.last = C.first y r s)
    (choice : C.target = pick (d := d) (n := n) τ target)
    (slots : Calibrated (bank G) J ((X).estimate i q.1 q.2) C e selected original test outcome) :
    Works G b c j solo 0 p τ q target (slice e) (program A C) := by
  have eqRepair : ∀ y r s, (K).repair y r s =
      slotRepair J ((X).estimate i q.1 q.2) (original r s) (test y) C.fuel := by
    intro y r s
    rw [fuel]
    exact sameRepair G b i q.1 q.2 y r s
  have selectedTarget := choice.trans (pick_eq G b c j τ target)
  have eqAnswer : CandidateCheck.answer K p.site C.target (localWitness G b c j p q) =
      label J outcome := by
    rw [selectedTarget]
    exact answer_label G b c j solo 0 p τ q target
  have vfy := verified («L» := bank G) («K» := J) (I := ((X).estimate i q.1 q.2))
    K p.site (localWitness G b c j p q) A C e selected original test outcome
    fit meter clock used (read_label G b c j solo 0 p τ q) eqRepair eqAnswer endSlot slots
  let realizes := fun u : Fin Idx → Bool =>
    CandidateCheck.Verified J K ((X).estimate i q.1 q.2) p.site u (localWitness G b c j p q)
      (RecorderControllerSetup.inner G (slice e)) (program A C)
  exact Eq.mp (congrArg realizes selectedTarget) vfy

end
end OwfCommit.TrialWireFinalVaried
