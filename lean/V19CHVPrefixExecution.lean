import V19CHVReturnedOracle
import V19CHVHonestExecution
import V19FixedCHVEndpoint

/-! Run the supplied pre-output portion of the CHV extractor on the
actual selected-source state, then call the original sender's output
oracle. The two readout policies share this complete prefix. -/
namespace OwfCommit.V19CHVPrefixExecution

open NativeSenderOpening V19PublicKey V19OperationalPooledCHV V19PrivateStopping
open InteractiveHashing NativeIHSource ProverInstruments V19HeavyParentInstrument
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19OperationalPooledCHV.copyAt from V19OperationalPooledCHV
open private OwfCommit.V19HeavyPublicRecorder.initialRaw OwfCommit.V19HeavyPublicRecorder.inertPrefix
  from V19HeavyPublicRecorder
open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19FixedCHVEndpoint.extractionDenominator from V19FixedCHVEndpoint
open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut
open private OwfCommit.V19OperationalPooledCHV.contextCut from V19OperationalPooledCHV
open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "D₀" => (OwfCommit.V19HeavyCapturedCut.recording I f N₀ n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "cut₀" => (OwfCommit.V19OperationalPooledCHV.contextCut (normal := normal) c j)
local notation "fp" => (V19SourceExtraction.fingerprints (d n) b)
local notation "P₀" => (V19OperationalPooledCHV.program X c j context)
local notation "fit₀" => ((V19Grid.normal_iff I.wire f n).mp normal)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ V19SourceExtraction.fingerprintBits (d n) b; positivity⟩⟩
abbrev Pick := Choice (Q).T (V19ProtectedMiss.sitesAt I f n) (Q).padded
abbrev Coord := V19CHVWireOracle.Coordinate N₀
abbrev Tape (n d : ℕ) := PublicTranscript (V19SourceExtraction.pivots n d) (V19Parameters.output n 0)
abbrev Schedule := V19SourceExtraction.schedule (d := d n) cut₀ context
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
  (V19CHVSourceInput.selectedProgram X c j).continueWith fun
    | some (pick,some (t,ctrl,memory)) =>
      OwfCommit.V19CHVSourceInput.reportMap (K v pick (t,ctrl)) (Option.map fun o => (pick,memory,o))
    | _ => Program.pure none (N₀).memory

abbrev distribution := (prefixProgram X c j context K v).run (N₀).initial

abbrev target := V19SourceExtraction.target cut₀ context (f n) fit₀ fp (Equiv.refl _) v

/-- Evaluate Good on the two observed values only. It is a scoring
function, and is absent from the pre-output program. -/
def good (θ : Fin contexts) (value : Bits (V19SourceExtraction.labelWidth n (d n)))
    (obs : Fin (fp).experiment.seeds × Fin (2^b)) : Bool :=
  decide ((P₀).format.Good value (θ,obs))

def observedAfter : Option (Frame X c) × State (N₀).memory → PMF Bool
  | (none,_) => PMF.pure false
  | (some (pick,mem,τ,q),σ) =>
    (V19CHVJointOracle.labels
      (V19CHVOutputOracle.pairedProgram X c j context (v.1,pick) τ mem (some q)) σ).map
      (V19CHVLastStep.readyPairTest (P₀).index (target (b := b) c j context v) (good X c j context))

def observed := ((distribution X c j context K v).bind (observedAfter X c j context v) true).toReal

def meanObserved := ∑ v, (Schedule (normal := normal) c j context).weight v *
  observed X c j context K v

/-- The external CHV estimate concerns the good-pair event of the
unmodified native output oracle after this pre-call strategy. -/
def Extracts (C : ℕ+) (ε : ℝ) : Prop :=
  0 < ε → ε < V19CHVHonestExecution.score X c j context →
    ε^2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
      meanObserved X c j context K

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
theorem pair_le_score : (Q).pair c j ≤ V19CHVHonestExecution.score X c j context := by
  rw [V19CHVHonestExecution.score_eq]
  let factory := X.factory
  let init := OwfCommit.V19HeavyPublicRecorder.initialRaw (d := d) I f n accuracy b X.estimates
  let root := fun i t m ctrl (_ : V19RawSource.Raw (Q).T (Q).padded X.estimates
    (2^V19SourceExtraction.fingerprintBits (d n) b) (V19ProtectedMiss.indicesAt n) (2^b)) =>
    factory i t m ctrl
  exact V19SelectedPairCoupling.shared_avgPair_le I f X.circuit n normal
    factory (OwfCommit.V19PublicModel.positive I f normal) X.reflects sign X.blank (Q).W X.ref
    X.reference b X.estimate X.repair init root c (OwfCommit.V19OperationalPooledCHV.copyAt I f n c j)
    context (OwfCommit.V19HeavyPublicRecorder.inertPrefix I f X.circuit n b X.estimates)

end
end OwfCommit.V19CHVPrefixExecution
