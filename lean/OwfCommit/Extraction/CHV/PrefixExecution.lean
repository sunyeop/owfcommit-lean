import OwfCommit.Extraction.CHV.ReturnedOracle
import OwfCommit.Extraction.CHV.HonestExecution
import OwfCommit.Extraction.CHV.FixedCHVEndpoint

/-! Run the supplied pre-output portion of the CHV extractor on the
actual selected-source state, then call the original sender's output
oracle. The two readout policies share this complete prefix. -/
namespace OwfCommit.CHVPrefixExecution

open NativeSenderOpening PublicHashKey OperationalPooledCHV PrivateStopping
open InteractiveHashing NativeIHSource ProverInstruments HeavyParentInstrument
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.OperationalPooledCHV.copyAt from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.HeavyPublicRecorder.initialRaw OwfCommit.HeavyPublicRecorder.inertPrefix
  from OwfCommit.Recording.HeavySources.PublicRecorder
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f N₀ n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "cut₀" => (OwfCommit.OperationalPooledCHV.contextCut (normal := normal) c j)
local notation "fp" => (TreeSourceExtraction.fingerprints (d n) b)
local notation "P₀" => (OperationalPooledCHV.program X c j context)
local notation "fit₀" => ((ProtocolGrid.normal_iff I.wire f n).mp normal)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (d n) b; positivity⟩⟩
abbrev Pick := Choice (Q).T (ProtectedMiss.sitesAt I f n) (Q).padded
abbrev Coord := CHVWireOracle.Coordinate N₀
abbrev Tape (n d : ℕ) := PublicTranscript (TreeSourceExtraction.pivots n d) (ThresholdParameters.output n 0)
abbrev Schedule := TreeSourceExtraction.schedule (d := d n) cut₀ context
abbrev Frame := Pick X × (D₀).Memory × Tape n (d n) × Coord X

/-- The external algorithm implements its queries and rewinds up to
its last call. It can act on the sender memory and its reported control.
The earlier recorder memory stays with the native controller. -/
abbrev Queries := (Schedule (normal := normal) c j context).Context → Pick X → Coord X →
  Program (Option (Tape n (d n) × Coord X)) (N₀).memory

variable (K : Queries X c j context)
variable (v : (Schedule (normal := normal) c j context).Context)

/-- The original choice and earlier recorder memory are carried to the
last call. A prefix abort never runs the query circuit. -/
def prefixProgram : Program (Option (Frame X c)) (N₀).memory :=
  (CHVSourceInput.selectedProgram X c j).continueWith fun
    | some (pick,some (t,ctrl,memory)) =>
      OwfCommit.CHVSourceInput.reportMap (K v pick (t,ctrl)) (Option.map fun o => (pick,memory,o))
    | _ => Program.pure none (N₀).memory

abbrev distribution := (prefixProgram X c j context K v).run (N₀).initial

abbrev target := TreeSourceExtraction.target cut₀ context (f n) fit₀ fp (Equiv.refl _) v

/-- Evaluate Good on the two observed values only. It is a scoring
function, and is absent from the pre-output program. -/
def good (θ : Fin contexts) (value : Bits (TreeSourceExtraction.labelWidth n (d n)))
    (obs : Fin (fp).experiment.seeds × Fin (2^b)) : Bool :=
  decide ((P₀).format.Good value (θ,obs))

def observedAfter : Option (Frame X c) × State (N₀).memory → PMF Bool
  | (none,_) => PMF.pure false
  | (some (pick,mem,τ,q),σ) =>
    (CHVJointOracle.labels
      (CHVOutputOracle.pairedProgram X c j context (v.1,pick) τ mem (some q)) σ).map
      (CHVLastStep.readyPairTest (P₀).index (target (b := b) c j context v) (good X c j context))

def observed := ((distribution X c j context K v).bind (observedAfter X c j context v) true).toReal

def meanObserved := ∑ v, (Schedule (normal := normal) c j context).weight v *
  observed X c j context K v

/-- The external CHV estimate concerns the good-pair event of the
unmodified native output oracle after this pre-call strategy. -/
def Extracts (C : ℕ+) (ε : ℝ) : Prop :=
  0 < ε → ε < CHVHonestExecution.score X c j context →
    ε^2 / OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
      meanObserved X c j context K

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
theorem pair_le_score : (Q).pair c j ≤ CHVHonestExecution.score X c j context := by
  rw [CHVHonestExecution.score_eq]
  let factory := X.factory
  let init := OwfCommit.HeavyPublicRecorder.initialRaw (d := d) I f n accuracy b X.estimates
  let root := fun i t m ctrl (_ : RawSource.Raw (Q).T (Q).padded X.estimates
    (2^TreeSourceExtraction.fingerprintBits (d n) b) (ProtectedMiss.indicesAt n) (2^b)) =>
    factory i t m ctrl
  exact SelectedPairCoupling.shared_avgPair_le I f X.circuit n normal
    factory (OwfCommit.PublicModel.positive I f normal) X.reflects sign X.blank (Q).W X.ref
    X.reference b X.estimate X.repair init root c (OwfCommit.OperationalPooledCHV.copyAt I f n c j)
    context (OwfCommit.HeavyPublicRecorder.inertPrefix I f X.circuit n b X.estimates)

end
end OwfCommit.CHVPrefixExecution
