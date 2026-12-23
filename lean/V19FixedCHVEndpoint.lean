import V19OperationalPooledCHV

/-! Transfer the readout of one CHV extractor compiled at a fixed public
accuracy to the native OWF challenge experiment. -/
namespace OwfCommit.V19FixedCHVEndpoint

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open V19SourceExtraction V19OperationalPooledCHV
open V19HeavyPooledCHV (denominator fingerprintLoss)
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19OperationalPooledCHV.contextCut OwfCommit.V19OperationalPooledCHV.copyAt
  from V19OperationalPooledCHV
open private OwfCommit.V19HeavyPublicRecorder.initialRaw OwfCommit.V19HeavyPublicRecorder.inertPrefix
  from V19HeavyPublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)

private abbrev Component := Fin ((V19Grid.schedule I.wire f).componentsPred n + 1)
private abbrev Repetition := Fin ((V19Grid.schedule I.wire f).repetitionsPred n + 1)

local notation "fp" => (V19SourceExtraction.fingerprints (d n) b)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0, by change 0 < 2 ^ V19SourceExtraction.fingerprintBits (d n) b; positivity⟩⟩

private abbrev extractionDenominator (constant : ℕ+) :=
  (constant : ℝ) * (2 : ℝ)^V19Parameters.output n 0 * (labelWidth n (d n) : ℝ)^2

/-- A terminal readout and the CHV implication for the public accuracy at
which its extractor was compiled. -/
structure FixedEndpoint (constant : ℕ+) (ε : ℝ)
    (c : Component (I := I) (f := f) (n := n)) (j : Repetition (I := I) (f := f) (n := n)) where
  contexts : ℕ
  context : PMF (Fin contexts)
  readout : V19SourceExtraction.Readout
    (OwfCommit.V19OperationalPooledCHV.contextCut (normal := normal) c j) context (f n) fp
  chv : 0 < ε → ε < (V19OperationalPooledCHV.program X c j context).pairMass context →
    ε^2 / extractionDenominator (d := d) (n := n) constant ≤
      (V19SourceExtraction.family (OwfCommit.V19OperationalPooledCHV.contextCut (normal := normal) c j)
        context (f n) fp readout).terminal.originalMass

namespace FixedEndpoint

variable {X} {constant : ℕ+} {ε : ℝ}
  {c : Component (I := I) (f := f) (n := n)} {j : Repetition (I := I) (f := f) (n := n)}
  (P : FixedEndpoint X constant ε c j)

abbrev decoded := V19SourceExtraction.family
  (OwfCommit.V19OperationalPooledCHV.contextCut (normal := normal) c j) P.context (f n) fp P.readout

/-- The raw target readout on the OWF challenge, with no heavy-value test. -/
def read : Bits (d n) → PMF (Option (Bits n)) := P.decoded.transfer.inverterLaw

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
/-- The selected-source pair input includes the actual native shared-bank
pair experiment, with its original probabilities and aborts. -/
theorem pair_le : X.recorder.pair c j ≤
    (V19OperationalPooledCHV.program X c j P.context).pairMass P.context := by
  let factory := X.factory
  let initializer := OwfCommit.V19HeavyPublicRecorder.initialRaw (d := d) I f n accuracy b X.estimates
  let root := fun i t m ctrl (_ : V19RawSource.Raw X.recorder.T X.recorder.padded X.estimates
    (2^fingerprintBits (d n) b) (V19ProtectedMiss.indicesAt n) (2^b)) => factory i t m ctrl
  exact V19SelectedPairCoupling.shared_avgPair_le I f X.circuit n normal
    factory (OwfCommit.V19PublicModel.positive I f normal) X.reflects sign X.blank X.recorder.W X.ref
    X.reference b X.estimate X.repair initializer root c (OwfCommit.V19OperationalPooledCHV.copyAt I f n c j)
    P.context (OwfCommit.V19HeavyPublicRecorder.inertPrefix I f X.circuit n b X.estimates)

include P in
theorem pair_le_one : X.recorder.pair c j ≤ 1 := by
  refine le_trans (pair_le P) ?_
  unfold NativeIHSource.Program.pairMass
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

/-- The real challenge readout has the fixed-threshold CHV gain after the
fingerprint and challenge-distribution losses. -/
theorem lower (positive : 0 < ε) (reached : ε < X.recorder.pair c j)
    (run : InverterLaw d) (implemented : run n = P.read) :
    ε^2 / denominator (d := d) n constant - fingerprintLoss b ≤
      (inversionProbability f run n).toReal := by
  let S := P.decoded
  let D := extractionDenominator (d := d) (n := n) constant
  have original : ε^2 / D ≤ S.terminal.originalMass :=
    P.chv positive (reached.trans_le P.pair_le)
  have heavy : ε^2 / D - bucketBound n / ((2^b : ℕ) : ℝ) ≤ S.terminal.heavyMass := by
    linarith only [original, S.terminal.originalMass_le_witnessMass, S.terminal.witnessMass_eq,
      S.light_eq_fingerprint, S.fingerprintBudget.bound]
  have bucketPos : 0 < bucketBound n := by unfold bucketBound; positivity
  have game := S.transfer.challengeSuccess_eq_inversionProbability run implemented
  have bound := (div_le_div_of_nonneg_right (heavy.trans S.heavy_le_transfer) bucketPos.le).trans
    ((S.transfer.change_of_measure bucketPos).trans_eq game)
  have cancel : bucketBound n / ((2^b : ℕ) : ℝ) / bucketBound n = 1 / ((2^b : ℕ) : ℝ) := by
    rw [div_div,mul_comm (((2^b : ℕ) : ℝ)),← div_div,div_self bucketPos.ne']
  rw [sub_div,cancel,div_div] at bound
  exact bound

end FixedEndpoint
end
end OwfCommit.V19FixedCHVEndpoint
