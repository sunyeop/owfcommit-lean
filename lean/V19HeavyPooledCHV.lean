import V19HeavyPublicRecorder
import V19SelectedPairCoupling
import V19HeavyPooledInversion
import V19MeasuredExtraction
import V19PublicRepairSchedule

/-! At each physical copy, apply CHV to its own native selected-source
sender. One fair-bit inverter pools these programs at every length. -/
namespace OwfCommit.V19HeavyPooledCHV

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open NativeIHSource V19SourceExtraction
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19HeavyPairExtraction.bucket from V19HeavyPairExtraction
open private OwfCommit.V19HeavyPublicRecorder.initialRaw from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev A := V19Grid.schedule I.wire f
private abbrev J (n : ℕ) := Fin ((A I f).componentsPred n+1)
private abbrev Reps (n : ℕ) := Fin ((A I f).repetitionsPred n+1)
private abbrev Copy (n : ℕ) := Fin ((A I f).copies.count n)
private abbrev copyAt (n : ℕ) (c : J I f n) (j : Reps I f n) : Copy I f n :=
  V19MarkedDecomposition.componentCopies (A I f) n c j

/-- The common denominator in each native copy. -/
def denominator (n : ℕ) (constant : ℕ+) : ℝ :=
  (constant : ℝ) * (2 : ℝ)^V19Parameters.output n 0 * (labelWidth n (d n) : ℝ)^2 * bucketBound n

theorem denominator_pos (n : ℕ) (constant : ℕ+) : 0 < denominator (d := d) n constant := by
  have label : 0 < labelWidth n (d n) := Nat.lt_of_lt_of_le (V19Parameters.output_pos n 0) (Nat.le_add_right _ _)
  unfold denominator bucketBound
  positivity

def fingerprintLoss (b : ℕ) : ℝ := 1 / ((2^b : ℕ) : ℝ)

/-- The native inputs to the scheduled retained recorder. The root
trial is supplied by `nativeFactory` rather than by the template. -/
structure Native (n : ℕ) (normal : (A I f).normal n = true) (sign : Bool) (accuracy b : ℕ) where
  circuit : Circuit
  reflects : V19InstrumentReflection.Implementation circuit
  Outcome : Type
  Estimate : Type
  finiteOutcome : Fintype Outcome
  finiteEstimate : Fintype Estimate
  template : Copy I f n → Transcript → Message → circuit.Control →
    @Plan Outcome Estimate (Bits (F.width n)) circuit.memory finiteOutcome finiteEstimate inferInstance
  blank : Fin circuit.memory
  estimates : ℕ
  ref : ℕ
  reference : Fin ref
  estimate : Copy I f n → Transcript → circuit.Control → Instrument (Option (Fin estimates)) circuit.memory
  repair : letI := finiteOutcome
    letI := finiteEstimate
    V19HeavyPublicRecorder.SourceRepair I f circuit n normal reflects sign template blank accuracy b estimates

namespace Native

variable {I f} {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool} {accuracy b : ℕ}
    (X : Native I f n normal sign accuracy b)

instance : Fintype X.Outcome := X.finiteOutcome
instance : Fintype X.Estimate := X.finiteEstimate

/-- This is the same physical recorder used by the public-model pair. -/
abbrev recorder :=
  V19HeavyPublicRecorder.recorder I f X.circuit n normal X.reflects sign X.template X.blank accuracy b
    X.estimates X.ref X.reference X.estimate X.repair

theorem scheduled :
    X.recorder.W = V19PublicModelSchedule.trials I f n accuracy ∧
      X.recorder.T = V19PublicModelSchedule.stops I f n accuracy ∧
      X.recorder.padded = V19PublicModelSchedule.paddedSlots I f n :=
  V19HeavyPublicRecorder.scheduled I f X.circuit n normal X.reflects sign X.template X.blank accuracy b
    X.estimates X.ref X.reference X.estimate X.repair
end Native

section Ends

variable {I f} {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)

private abbrev Q := X.recorder
private abbrev contextCut {contexts : ℕ} (c : J I f n) (j : Reps I f n) :=
  OwfCommit.V19HeavyPairExtraction.bucket (contexts := contexts) I f n normal (copyAt I f n c j)
private abbrev exactFingerprint := V19SourceExtraction.fingerprints (d n) b

local instance : Nonempty (Fin (V19SourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ V19SourceExtraction.fingerprintBits (d n) b; positivity⟩⟩

abbrev program (c : J I f n) (j : Reps I f n) {contexts : ℕ} (context : PMF (Fin contexts)) :=
  V19SelectedPairCoupling.program I f (Q X).circuit n normal b (Q X).ops (Q X).initial
    (Q X).base c (copyAt I f n c j) context (W := (Q X).W)

/-- A copy supplies its target-indexed extractor and the external CHV
theorem for that very native sender. There is no pair-probability premise. -/
structure Endpoint (constant : ℕ+) (c : J I f n) (j : Reps I f n) where
  contexts : ℕ
  context : PMF (Fin contexts)
  readout : V19SourceExtraction.Readout (contextCut (normal := normal) c j) context (f n) (exactFingerprint (d := d) (n := n) (b := b))
  chv : (program X c j context).CHV context
    (V19SourceExtraction.family (contextCut (normal := normal) c j) context (f n)
      (exactFingerprint (d := d) (n := n) (b := b)) readout).terminal constant

variable {X} {constant : ℕ+} {c : J I f n} {j : Reps I f n}

abbrev Endpoint.decoded (P : Endpoint X constant c j) :=
  V19SourceExtraction.family (contextCut (normal := normal) c j) P.context (f n)
    (exactFingerprint (d := d) (n := n) (b := b)) P.readout

def Endpoint.read (P : Endpoint X constant c j) : Bits (d n) → PMF (Option (Bits n)) :=
  P.decoded.transfer.inverterLaw

/-- The original-circuit memory is only used to decode a checked reflected
report from the lifted memory. This auxiliary recording is never run. -/
private def auxiliary (X : Native I f n normal sign accuracy b) :
    Copy I f n → Transcript → X.circuit.Control →
    SourceStopExecution.Recorder.Operations (V19ProtectedMiss.sitesAt I f n) X.recorder.padded X.circuit.memory
      X.estimates (2^fingerprintBits (d n) b) (V19ProtectedMiss.indicesAt n) (2^b) (Bits (d n)) :=
  fun _ _ _ => {
    estimate := V19TrialDilation.halt none _
    lookahead := 1
    accepted := fun _ => false
    index := fun _ _ => ⟨0,by change 0 < 2 ^ V19Parameters.output n 0; positivity⟩
    image := fun _ _ _ => false
    heavy := fun _ _ => ∅
    fingerprint := V19LoggedFingerprint.fingerprint (d n) b
    repair := fun _ _ _ _ => V19TrialDilation.halt false _ }

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
/-- The native per-copy lower bound, including both the zero-pair case
and the actual shared retained bank. -/
theorem Endpoint.lower (P : Endpoint X constant c j) (run : InverterLaw d)
    (implemented : run n = P.read) :
    (X.recorder.pair c j)^2 / denominator (d := d) n constant - fingerprintLoss b ≤
      (inversionProbability f run n).toReal := by
  let ε := X.recorder.pair c j
  by_cases pos : 0 < ε
  · let factory := V19HeavyPublicRecorder.nativeFactory I f X.circuit n normal X.reflects sign X.template
    let initializer := OwfCommit.V19HeavyPublicRecorder.initialRaw (d := d) I f n accuracy b X.estimates
    let root := fun i t m ctrl (_ : V19RawSource.Raw X.recorder.T X.recorder.padded X.estimates
      (2^fingerprintBits (d n) b) (V19ProtectedMiss.indicesAt n) (2^b)) => factory i t m ctrl
    have law := V19SelectedPairCoupling.shared_inversion_lower I f X.circuit n normal
      factory (OwfCommit.V19PublicModel.positive I f normal) X.reflects sign X.blank X.recorder.W X.ref
      X.reference b X.estimate X.repair initializer root c (copyAt I f n c j) P.context (auxiliary X)
      P.readout constant ε pos (by exact le_rfl) P.chv run implemented
    exact law
  · have nonneg : 0 ≤ ε := ENNReal.toReal_nonneg
    have zero : ε = 0 := le_antisymm (le_of_not_gt pos) nonneg
    change ε^2 / _ - _ ≤ _
    rw [zero]
    simpa [fingerprintLoss] using
      (le_trans (neg_nonpos.mpr (show 0 ≤ 1 / ((2^b : ℕ) : ℝ) by positivity))
        (show 0 ≤ (inversionProbability f run n).toReal from ENNReal.toReal_nonneg))

end Ends

/-- One family of native descriptions and target readouts at all lengths.
No maximizing copy or separately selected per-length inverter is used. -/
structure Family (sign : Bool) (accuracy : ℕ) (b : ℕ → ℕ) (constants : ℕ → ℕ+) where
  length : ∀ n (normal : (A I f).normal n = true), Native I f n normal sign accuracy (b n)
  endpoint : ∀ n normal (c : J I f n) (j : Reps I f n), Endpoint (length n normal) (constants n) c j

namespace Family

variable {I f} {sign : Bool} {accuracy : ℕ} {b : ℕ → ℕ} {constants : ℕ → ℕ+}
    (X : Family I f sign accuracy b constants)

/-- Each selected public copy uses its own endpoint; rejected lengths
produce an abort. -/
def read (n : ℕ) (c : J I f n) (j : Reps I f n) : Bits (d n) → PMF (Option (Bits n)) :=
  if normal : (A I f).normal n = true then (X.endpoint n normal c j).read else fun _ => PMF.pure none

def pooled : InverterLaw d := V19HeavyPooledInversion.pooled I f X.read

/-- A natural-number copy selector acts at every length. The mismatching
padding values abort, just like the fair-bit pooled implementation. -/
def branch (i j : ℕ) : InverterLaw d := fun n y =>
  if hi : i < (A I f).componentsPred n+1 then
    if hj : j < (A I f).repetitionsPred n+1 then X.read n ⟨i,hi⟩ ⟨j,hj⟩ y
    else PMF.pure none
  else PMF.pure none

private theorem branch_at (n : ℕ) (i : J I f n) (j : Reps I f n) :
    X.branch i.val j.val n = X.read n i j := by
  funext y
  unfold branch
  rw [dite_eq_left i.isLt,dite_eq_left j.isLt]

/-- The copied physical pair and the selected native CHV run use the
same public (component, repetition) indices. -/
theorem copy_lower (n : ℕ) (normal : (A I f).normal n = true) (i : J I f n) (j : Reps I f n) :
    ((X.length n normal).recorder.pair i j)^2 / denominator (d := d) n (constants n) - fingerprintLoss (b n) ≤
      (V19HeavyPooledInversion.experiment (f n) (X.read n i j) true).toReal := by
  have runAt : X.branch i.val j.val n = (X.endpoint n normal i j).read := by
    rw [branch_at,read,dite_eq_left normal]
  have copyBound := (X.endpoint n normal i j).lower (X.branch i.val j.val) runAt
  have same : inversionProbability f (X.branch i.val j.val) n =
      V19HeavyPooledInversion.experiment (f n) (X.read n i j) true := by
    unfold inversionProbability V19HeavyPooledInversion.experiment
    rw [branch_at]
    rfl
  rw [same] at copyBound
  exact copyBound

/-- The physical averaged pair mass produces a lower bound on the actual
single fixed-fair-bit inverter for all normal lengths. -/
theorem lower (n : ℕ) (normal : (A I f).normal n = true) :
    (V19OrderedPublic.forcedAverage I f n (X.length n normal).recorder.pair /
      (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / denominator (d := d) n (constants n) - fingerprintLoss (b n) ≤
      (inversionProbability f X.pooled n).toReal :=
  V19HeavyPooledInversion.lower I f X.read n (X.length n normal).recorder.pair
    (denominator (d := d) n (constants n)) (fingerprintLoss (b n))
    (denominator_pos (d := d) n (constants n)) (by unfold fingerprintLoss; positivity) (X.copy_lower n normal)

/-- One uniform implementation suffices; the certificate never chooses
a new inverter when the input length changes. -/
theorem lower_of_run (M : ComputationModel d) (inverter : M.UniformQPT)
    (implemented : M.run inverter = X.pooled)
    (n : ℕ) (normal : (A I f).normal n = true) :
    (V19OrderedPublic.forcedAverage I f n (X.length n normal).recorder.pair /
      (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / denominator (d := d) n (constants n) - fingerprintLoss (b n) ≤
      (inversionProbability f (M.run inverter) n).toReal := by
  rw [implemented]
  exact X.lower n normal

/-- Construct the public extraction certificate from the native physical
pair and one uniform implementation of the fair-bit inverter. -/
theorem extraction (M : ComputationModel d) (inverter : M.UniformQPT)
    (implemented : M.run inverter = X.pooled)
    (n : ℕ) (normal : (A I f).normal n = true) (threshold floor : ℝ)
    (nonnegative : 0 ≤ threshold)
    (budget : floor ≤ (threshold / (V19OrderedPublic.repetitionCount I f n : ℝ))^2 /
      denominator (d := d) n (constants n) - fingerprintLoss (b n)) :
    V19PublicModel.Extraction f (M.run inverter) n
      (V19OrderedPublic.forcedAverage I f n (X.length n normal).recorder.pair) threshold floor :=
  V19PublicModel.Extraction.pooled I X.read (X.length n normal).recorder.pair rfl
    (denominator (d := d) n (constants n)) (fingerprintLoss (b n))
    (denominator_pos (d := d) n (constants n)) (by unfold fingerprintLoss; positivity) nonnegative
    (X.copy_lower n normal) (congrFun implemented n) budget

open private OwfCommit.V19PublicModel.Protocol OwfCommit.V19PublicModel.allocation
  OwfCommit.V19PublicModel.delta from V19PublicModel

/-- Install the extraction certificate in the scheduled public repair
entrypoint. The remaining inputs identify the collision program, sender
opening and local repair guarantees. -/
def repairLength {M : ComputationModel d} {B : SenderSemantics} (attacker : B.Attack)
    (collision : F.Attack) (inverter : M.UniformQPT) (implemented : M.run inverter = X.pooled)
    (n exponent : ℕ) (normal : (A I f).normal n = true)
    (valid : (X.length n normal).recorder.Valid)
    (openingMap : OpeningRepresentation.Map (X.length n normal).recorder.opening
      (B.openingTest (OwfCommit.V19PublicModel.Protocol I f) attacker n))
    (implementsCollision : (X.length n normal).recorder.collision = F.targetHashGame.experiment collision n)
    (repair : V19PublicRepairSchedule.Repair (X.length n normal).recorder valid
      (V19PublicRepairSchedule.nativeCutoff (X.length n normal).recorder accuracy))
    (budget : inversePower n exponent ≤
      ((OwfCommit.V19PublicModel.allocation I f n accuracy (X.length n normal).recorder.W /
        ((X.length n normal).recorder.T : ℝ)) / (V19OrderedPublic.repetitionCount I f n : ℝ))^2 /
        denominator (d := d) n (constants n) - fingerprintLoss (b n)) :
    V19PublicRepairSchedule.Length I f attacker sign accuracy exponent n collision inverter where
  normal := normal
  recorder := (X.length n normal).recorder
  valid := valid
  scheduled := (X.length n normal).scheduled
  openingMap := openingMap
  implementsCollision := implementsCollision
  pairExtraction := X.extraction M inverter implemented n normal _ _ (by
    unfold OwfCommit.V19PublicModel.allocation
    positivity) budget
  localRepair := repair
end Family

end
end OwfCommit.V19HeavyPooledCHV
