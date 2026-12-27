import OwfCommit.Protocol.NativeAssembly
import OwfCommit.Recording.HeavySources.InstalledEstimate

/-! Install the native value estimator in the shared recorder and assemble a
public run from the physical fixed-seed repair bounds. -/
namespace OwfCommit.OperationalSourceEstimate

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey
open SourceStopExecution SourceRepairCost SourceRootReadout PrivateStopping
open HeavyInstalledEstimate PublicRepairSchedule
open Filter
open scoped Classical
noncomputable section

open private OwfCommit.PublicModel.positive OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.PublicModel.Recorder.D from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred OwfCommit.HeavyPublicRecorder.stopPred
  OwfCommit.HeavyPublicRecorder.padPred from OwfCommit.Recording.HeavySources.PublicRecorder
open private OwfCommit.PublicRepairSchedule.maskLaw
  OwfCommit.PublicRepairSchedule.root OwfCommit.PublicRepairSchedule.candidates from OwfCommit.Binding.Reduction.PublicRepairSchedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy (n : ℕ) := Fin ((A I f).copies.count n)
private abbrev Component (n : ℕ) := Fin ((A I f).componentsPred n+1)
private abbrev Repetition (n : ℕ) := Fin ((A I f).repetitionsPred n+1)
private abbrev labels (pairs : ℕ) := 2*(pairs+1)+1

/-- The small sender and physical root plan, with the repair acting on the
native lookahead workspace. The source estimator is derived from the sender. -/
structure Input (n : ℕ) (normal : (A I f).normal n = true) (sign : Bool) (k b pairs : ℕ) where
  circuit : Circuit
  reflects : InstrumentReflection.Implementation circuit
  Outcome : Type
  Estimate : Type
  finiteOutcome : Fintype Outcome
  finiteEstimate : Fintype Estimate
  factory : Copy I f n → Transcript → Message → circuit.Control →
    @Plan Outcome Estimate (Bits (F.width n)) circuit.memory finiteOutcome finiteEstimate inferInstance
  blank : Fin circuit.memory
  ref : ℕ
  reference : Fin ref
  repair : letI := finiteOutcome
    letI := finiteEstimate
    HeavyOperationalRecorder.SourceRepair I f circuit n normal reflects sign factory blank k b (labels pairs)

namespace Input

variable {I f} {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool} {k b pairs : ℕ}
  (X : Input I f n normal sign k b pairs)

instance : Fintype X.Outcome := X.finiteOutcome
instance : Fintype X.Estimate := X.finiteEstimate

/-- Each public copy uses its own source-prefix estimator on the small
sender register. The supplied root plan is installed unchanged. -/
def native : OperationalPooledCHV.Native I f n normal sign k b where
  circuit := X.circuit
  reflects := X.reflects
  Outcome := X.Outcome
  Estimate := X.Estimate
  finiteOutcome := X.finiteOutcome
  finiteEstimate := X.finiteEstimate
  factory := X.factory
  blank := X.blank
  estimates := labels pairs
  ref := X.ref
  reference := X.reference
  estimate := estimateAt I f X.circuit n normal sign pairs
  repair := X.repair

local notation "Q" => X.native.recorder
local notation "N" => nativeCutoff (Q) k
local notation "physicalCopy" => MarkedDecomposition.componentCopies (A I f) n

/-- The raw CMSZ bounds on the estimator repeated on the small register,
and on each actual enlarged coarse repair measurement with its seed fixed. -/
structure SourceTails : Prop where
  repeatEstimate : ∀ (i : Copy I f n) (t : Transcript) (ctrl : X.circuit.Control) (ρ : State X.circuit.memory),
    eventProb (repeatLaw (estimateAt I f X.circuit n normal sign pairs i t ctrl) ρ)
      (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N
  repairedPair : ∀ (c : Component I f n) (j : Repetition I f n) (p : Row (OwfCommit.PublicModel.Recorder.D (Q) c)),
    some p ∈ (HeavyCapturedCut.before I f (Q).circuit n normal (Q).ops
      (Q).initial (Q).base c (physicalCopy c j) (W := (Q).W)).support →
    ∀ (ρ : State (Q).circuit.memory) (slot : Fin (Q).padded)
      (seed : Fin (2^TreeSourceExtraction.fingerprintBits (d n) (Q).b)),
    eventProb (HeavySourceEstimate.FixedSeed.repairedPairSeed
      ((Q).ops (physicalCopy c j) p.transcript p.control) ⟨true,ρ⟩ slot seed)
      (fun a => η N < |rawValue pairs a.1-rawValue pairs a.2|) ≤ failure (sourceBins (Q)) N

local notation "maskLaw" => OwfCommit.PublicRepairSchedule.maskLaw (Q)
local notation "rootPlan" => OwfCommit.PublicRepairSchedule.root (Q)
local notation "candidates" => OwfCommit.PublicRepairSchedule.candidates (Q)

/-- Calibration of the actual root repair on reached mask rows, at the
same cutoff as the source estimator and its fixed-seed repair. -/
structure RootRates (word : X.native.ReachedRootLaw) (root : X.native.RootRepair) : Prop where
  preserves : RootEntrancePreserves (Q)
  cycleRate : ∀ (c : Component I f n) (j : Repetition I f n) m (hm : some m ∈ (maskLaw c j).support) ω,
    ((X.native.valid word root).repair c j m hm).prefixes.cycleRate () ω ≤ cycle ((candidates c j m).card+2) N
  terminalRate : ∀ (c : Component I f n) (j : Repetition I f n) m (hm : some m ∈ (maskLaw c j).support) ω,
    ((X.native.valid word root).repair c j m hm).prefixes.finalRate () ω ≤ terminal N

set_option maxHeartbeats 1200000 in
/-- The scheduled repair instance obtains its source field directly from
the installed estimate and the primitive local pair tails. -/
def calibratedRepair (word : X.native.ReachedRootLaw) (root : X.native.RootRepair)
    (source : X.SourceTails) (rates : X.RootRates word root) :
    Repair (Q) (X.native.valid word root) N where
  source := HeavyInstalledEstimate.sourceField I f X.circuit n normal sign pairs X.factory
    (OwfCommit.PublicModel.positive I f normal) X.reflects X.blank
    (OwfCommit.HeavyPublicRecorder.trialPred I f n k) (OwfCommit.HeavyPublicRecorder.stopPred I f n k)
    (OwfCommit.HeavyPublicRecorder.padPred I f n) b (HeavyBankSize.capacity I f n (Q).T) X.ref X.reference
    X.repair (Q).initial (Q).base (Q).reflects N source.repeatEstimate source.repairedPair
  rootPreserves := rates.preserves
  rootCycle := rates.cycleRate
  rootTerminal := rates.terminalRate

/-- The backend's original opening map on the small sender. -/
abbrev OpeningMap {B : SenderSemantics} (a : B.Attack) :=
  OpeningRepresentation.Map
    (NativeSenderOpening.test X.circuit (OwfCommit.PublicModel.Protocol I f) n ((ExchangeGrammar.rule I.wire f).valid n))
    (B.openingTest (OwfCommit.PublicModel.Protocol I f) a n)

/-- Assemble a run with the actual shared source estimator, the retained
physical root plan and the two-stage collision implementation. -/
def run {B : SenderSemantics} (a : B.Attack) (attack : F.Attack)
    (word : X.native.ReachedRootLaw) (root : X.native.RootRepair)
    (source : X.SourceTails) (rates : X.RootRates word root) (opening : X.OpeningMap a)
    (stages : HeavyCollisionProgram.Stages (Q) attack) :
    NativeAssembly.Run I f a attack X.native where
  word := word
  root := root
  opening := opening
  stages := stages
  repair := X.calibratedRepair word root source rates

/-- Local evidence at a normal length for the supplied implementations. -/
structure LocalRun {B : SenderSemantics} (a : B.Attack) (attack : F.Attack) where
  word : X.native.ReachedRootLaw
  root : X.native.RootRepair
  source : X.SourceTails
  rates : X.RootRates word root
  opening : X.OpeningMap a
  stages : HeavyCollisionProgram.Stages (Q) attack

end Input

section Uniform

variable {I f} {sign : Bool} {k exponent : ℕ} {C : ℕ → ℕ+} {pairs : ℕ → ℕ}
  (inputs : ∀ n (normal : (A I f).normal n = true),
    Input I f n normal sign k (HeavyPooledBudget.bits (d := d) n exponent (C n)) (pairs n))
  (endpoints : ∀ n normal (c : Component I f n) (j : Repetition I f n),
    OperationalPooledCHV.Endpoint (inputs n normal).native (C n) c j)

/-- The per-copy CHV endpoints for exactly the recorders built by `Input.native`. -/
def pooledFamily : OperationalPooledCHV.Family I f sign k
    (fun n => HeavyPooledBudget.bits (d := d) n exponent (C n)) C where
  length := fun n normal => (inputs n normal).native
  endpoint := endpoints

/-- Run one implemented pooled inverter and one collision attacker across
all lengths. The per-length evidence is used on the eventual normal runs. -/
def programs {M : ComputationModel d} {B : SenderSemantics} (a : B.Attack)
    (inverter : M.UniformQPT) (inverts : M.run inverter = (pooledFamily inputs endpoints).pooled)
    (collision : F.Attack)
    (localRuns : ∀ᶠ n in atTop, ∀ normal, Nonempty ((inputs n normal).LocalRun a collision)) :
    NativeAssembly.Programs I f (M := M) a sign k exponent C where
  family := pooledFamily inputs endpoints
  inverter := inverter
  inverts := inverts
  collision := collision
  runs := localRuns.mono fun n runs normal => by
    obtain ⟨h⟩ := runs normal
    exact ⟨(inputs n normal).run a collision h.word h.root h.source h.rates h.opening h.stages⟩

end Uniform
end
end OwfCommit.OperationalSourceEstimate
