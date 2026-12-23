import V19MeasuredExtraction
import V19PublicHiding
import V19PublicModelAsymptotic

/-! Assemble the stopped native commitment from its actual source and root
recorders. The inverter and the two-stage collision attacker are single
programs across security lengths; per-length data describe their runs. -/
namespace OwfCommit.V19PublicModel

open Filter NativeSenderOpening ProverInstruments RecorderInstrument V19PrivateStopping
open V19PublicKey V19NativeCoverage SourceStopExecution.Recorder V19PublicModelAsymptotic
open ArgumentReduction ArgumentTheorem VerifiedSimulation
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut
open private OwfCommit.V19RecordedBindingBound.LocalRepair OwfCommit.V19RecordedBindingBound.forcedAverage_mono
  from V19RecordedBindingBound
open private OwfCommit.ofReal_inversePower OwfCommit.scaled_collision from MainTheorem

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev A := V19Grid.schedule I.wire f
private abbrev Protocol := V19PublicTheorem.protocol I.wire f
private abbrev G (n : ℕ) := V19OrderedPublic.publicCount I f n
private abbrev s (n : ℕ) := (A I f).repetitionsPred n+1
private abbrev J (n : ℕ) := (A I f).componentsPred n+1
private abbrev Copy (n : ℕ) := Fin ((A I f).copies.count n)
private abbrev copy {n : ℕ} := V19MarkedDecomposition.componentCopies (A I f) n
private abbrev slots (n : ℕ) := V19ProtectedMiss.sitesAt I f n
private abbrev seeds (n b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b
private abbrev indices := V19ProtectedMiss.indicesAt
private abbrev fp (n b : ℕ) := V19LoggedFingerprint.fingerprint (d n) b
private abbrev mean (n : ℕ) := V19OrderedPublic.forcedAverage I f n

private theorem positive {n : ℕ} (normal : (A I f).normal n = true) : 1 ≤ n := by
  have := (V19Grid.normal_iff I.wire f n).mp normal
  omega

/-- The concrete stopped recorders at one length, with the public schedule
and orientation already fixed. -/
structure Recorder (n : ℕ) (normal : (A I f).normal n = true) (sign : Bool) where
  circuit : Circuit
  trialsPred : ℕ
  stopsPred : ℕ
  paddedPred : ℕ
  estimates : ℕ
  fingerprintBits : ℕ
  Outcome : Type
  Estimate : Type
  finiteOutcome : Fintype Outcome
  finiteEstimate : Fintype Estimate
  ops : Copy I f n → Transcript → circuit.Control → Operations (slots I f n) (paddedPred+1)
    circuit.memory estimates (seeds (d := d) n fingerprintBits) (indices n) (2^fingerprintBits) (Bits (d n))
  initial : Copy I f n → V19RawSource.Raw (stopsPred+1) (paddedPred+1) estimates
    (seeds (d := d) n fingerprintBits) (indices n) (2^fingerprintBits)
  base : Copy I f n → Transcript → Message → circuit.Control → V19RawSource.Raw (stopsPred+1) (paddedPred+1)
    estimates (seeds (d := d) n fingerprintBits) (indices n) (2^fingerprintBits) →
    @Plan Outcome Estimate (Bits (F.width n)) circuit.memory finiteOutcome finiteEstimate inferInstance
  reflects : V19InstrumentReflection.Implementation circuit

namespace Recorder

variable {I f} {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool} (Q : Recorder I f n normal sign)

instance finiteOutcomeInst : Fintype Q.Outcome := Q.finiteOutcome
instance finiteEstimateInst : Fintype Q.Estimate := Q.finiteEstimate

abbrev W := Q.trialsPred+1
abbrev T := Q.stopsPred+1
abbrev padded := Q.paddedPred+1
abbrev b := Q.fingerprintBits

private abbrev D (c : Fin (J I f n)) :=
  OwfCommit.V19HeavyCapturedCut.recording I f Q.circuit n normal Q.ops Q.initial Q.base c (W := Q.W)

/-- Realizability and local repair evidence for the physical recorders.
Fingerprint agreement is required only on supported input rows. -/
structure Valid : Type where
  pads : slots I f n ≤ Q.padded
  rootRead : NativeOnStops I f Q.circuit n normal Q.ops Q.reflects sign (positive I f normal)
    Q.initial Q.base (W := Q.W)
  sourceRead : ∀ c j, V19HeavyReadout.Readout I f Q.circuit n normal Q.b Q.ops Q.initial Q.base
    (positive I f normal) Q.reflects sign c (copy I f c j) (W := Q.W)
  fingerprint : ∀ c j (p : Row (Q.D c)),
    some p ∈ (V19HeavyCapturedCut.before I f Q.circuit n normal Q.ops Q.initial Q.base
      c (copy I f c j) (W := Q.W)).support →
    (Q.ops (copy I f c j) p.transcript p.control).fingerprint = fp (d := d) n Q.b
  repair : OwfCommit.V19RecordedBindingBound.LocalRepair I f Q.circuit n normal Q.ops Q.initial Q.base
    sign (positive I f normal) (fp (d := d) n Q.b) (W := Q.W)

def collision : PMF Bool := V19RawSource.experiment I f Q.circuit n normal Q.ops Q.initial Q.base
  some sign Q.reflects (positive I f normal) (fun _ => false) (W := Q.W)

/-- The original collapse game for the native circuit at this length. -/
def opening : OpeningTest := NativeSenderOpening.test Q.circuit (Protocol I f) n ((V19Abort.rule I.wire f).valid n)

def pair (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  V19HeavySourceCost.avgPair I f Q.circuit n normal Q.ops Q.initial Q.base (W := Q.W) c (copy I f c j)

def sampleCost : ℝ := (Q.padded : ℝ) * slots I f n / Q.T

private abbrev finiteRate (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  V19RecordedBindingBound.epsilonFin I f n normal (copy I f c j)

private abbrev outside := V19HeavyBindingBound.outsideBudget I f Q.circuit n normal Q.b
  Q.ops Q.initial Q.base (W := Q.W)

private abbrev fullRepair (V : Q.Valid) := V19HeavyBindingBound.repairBudget I f Q.circuit n normal
  Q.b Q.ops Q.initial Q.base (positive I f normal) sign V.repair

/-- Only the signed source loss and local root repair remain after removing
the separately bounded outside mass from the physical repair budget. -/
def baseRepair (V : Q.Valid) (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  Q.fullRepair V c j - Q.W * Q.outside c j

end Recorder

private abbrev delta (n k : ℕ) : ℝ := inversePower n k / G I f n
private abbrev allocation (n k W : ℕ) : ℝ := delta I f n k ^ 2 / (64*((W : ℝ)+1))

variable {M : ComputationModel d} {B : SenderSemantics}

/-- Executable interpretations and three separate local budgets. The
two-stop extraction certificate is indexed by the actual averaged physical
pair success and the uniform inverter's own law. -/
structure Length (a : B.Attack) (sign : Bool) (k l exponent n : ℕ)
    (collisionProgram : F.Attack) (inverter : M.UniformQPT) where
  normal : (A I f).normal n = true
  recorder : Recorder I f n normal sign
  valid : recorder.Valid
  openingMap : OpeningRepresentation.Map recorder.opening (B.openingTest (Protocol I f) a n)
  implementsCollision : recorder.collision = F.targetHashGame.experiment collisionProgram n
  polynomial : (G I f n)^2 * V19OrderedPublic.repetitionCount I f n * recorder.W ≤ (n+1)^l
  slotsBudget : mean I f n (fun _ _ => 25/(recorder.W : ℝ)) ≤ delta I f n k ^ 2/8
  samplingBudget : mean I f n (fun _ _ => recorder.sampleCost) ≤ allocation I f n k recorder.W
  pairExtraction : V19PublicModel.Extraction f (M.run inverter) n (mean I f n recorder.pair)
    (allocation I f n k recorder.W / (recorder.T : ℝ)) (inversePower n exponent)
  repairBudget : mean I f n (recorder.baseRepair valid) ≤ delta I f n k/16

/-- A finite native run whose collision probability is read directly
from the recorder. The quantitative bound is independent of the outer
hash attack language. -/
structure NativeLength (a : B.Attack) (sign : Bool) (k l exponent n : ℕ)
    (inverter : M.UniformQPT) where
  normal : (A I f).normal n = true
  recorder : Recorder I f n normal sign
  valid : recorder.Valid
  openingMap : OpeningRepresentation.Map recorder.opening (B.openingTest (Protocol I f) a n)
  polynomial : (G I f n)^2 * V19OrderedPublic.repetitionCount I f n * recorder.W ≤ (n+1)^l
  slotsBudget : mean I f n (fun _ _ => 25/(recorder.W : ℝ)) ≤ delta I f n k ^ 2/8
  samplingBudget : mean I f n (fun _ _ => recorder.sampleCost) ≤ allocation I f n k recorder.W
  pairExtraction : Extraction f (M.run inverter) n (mean I f n recorder.pair)
    (allocation I f n k recorder.W / (recorder.T : ℝ)) (inversePower n exponent)
  repairBudget : mean I f n (recorder.baseRepair valid) ≤ delta I f n k/16

def Length.native {a : B.Attack} {sign : Bool} {k l exponent n : ℕ}
    {attack : F.Attack} {inverter : M.UniformQPT}
    (Q : Length I f a sign k l exponent n attack inverter) :
    NativeLength I f (M := M) a sign k l exponent n inverter where
  normal := Q.normal
  recorder := Q.recorder
  valid := Q.valid
  openingMap := Q.openingMap
  polynomial := Q.polynomial
  slotsBudget := Q.slotsBudget
  samplingBudget := Q.samplingBudget
  pairExtraction := Q.pairExtraction
  repairBudget := Q.repairBudget

private theorem mean_add (n : ℕ) (a b : Fin (J I f n) → Fin (s I f n) → ℝ) :
    mean I f n (fun c j => a c j+b c j) = mean I f n a + mean I f n b := by
  simp only [V19OrderedPublic.forcedAverage,Finset.sum_add_distrib,add_div]

private theorem mean_mul (n : ℕ) (x : ℝ) (a : Fin (J I f n) → Fin (s I f n) → ℝ) :
    mean I f n (fun c j => x*a c j) = x*mean I f n a := by
  simp only [V19OrderedPublic.forcedAverage]
  rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [Finset.mul_sum]

private theorem mean_le (n : ℕ) (x : ℝ) (nonneg : 0 ≤ x) (a : Fin (J I f n) → Fin (s I f n) → ℝ)
    (le : ∀ c j, a c j ≤ x) : mean I f n a ≤ (s I f n : ℝ)*x := by
  apply (OwfCommit.V19RecordedBindingBound.forcedAverage_mono I f n le).trans
  have p : 0 < (G I f n : ℝ) := by dsimp [G,V19OrderedPublic.publicCount,V19PendingSelection.padded]; positivity
  have bound : (J I f n : ℝ) ≤ G I f n := by exact_mod_cast V19PendingSelection.le_padded (J I f n)
  unfold V19OrderedPublic.forcedAverage
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (div_le_iff₀ p).mpr
  convert mul_le_mul_of_nonneg_right bound (mul_nonneg (by positivity : 0 ≤ (s I f n : ℝ)) nonneg) using 1
  ring

namespace NativeLength

variable {I f} {a : B.Attack} {sign : Bool} {k l exponent n : ℕ}
  {inverter : M.UniformQPT} (Q : NativeLength I f (M := M) a sign k l exponent n inverter)

set_option maxRecDepth 1000 in
set_option maxHeartbeats 1800000 in
theorem below (large : 128 ≤ n+1)
    (collisionSmall : (Q.recorder.collision true).toReal ≤ inversePower n (k+k+l+1))
    (inversionSmall : (inversionProbability f (M.run inverter) n).toReal < inversePower n exponent)
    (tailSmall : (1/2 : ℝ)^(SequentialSoundness.logSquaredRounds n) ≤ inversePower n (k+l+1))
    (secondSmall : ∀ i, V19RecordedBindingBound.epsilonFin I f n Q.normal i ≤ inversePower n (k+k+(l+1))) :
    orient sign ((B.openingTest (Protocol I f) a n).signedGap (Protocol I f) n) < inversePower n k := by
  let g := (G I f n : ℝ)
  let r := (V19OrderedPublic.repetitionCount I f n : ℝ)
  let w := (Q.recorder.W : ℝ)
  let δ := delta I f n k
  let x := (↑(n+1) : ℝ)
  let rate := Recorder.finiteRate (I := I) (f := f) (normal := Q.normal)
  have xLarge : 128 ≤ x := by dsimp [x]; exact_mod_cast large
  have gGe : 1 ≤ g := by
    dsimp [g,G,V19OrderedPublic.publicCount,V19PendingSelection.padded]
    exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))
  have rGe : 1 ≤ r := by
    dsimp [r,V19OrderedPublic.repetitionCount,V19PendingSelection.padded]
    exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))
  have wGe : 1 ≤ w := by dsimp [w,Recorder.W]; exact_mod_cast Nat.succ_pos _
  have gs : 0 < g := by linarith
  have ws : 0 ≤ w := by linarith
  have δPos : 0 < δ := div_pos (inverse_pos n k) gs
  have δLe : δ ≤ 1 := (div_le_one gs).mpr ((inverse_le_one n k).trans gGe)
  have poly : g^2*r*w ≤ x^l := by dsimp [g,r,w,x]; exact_mod_cast Q.polynomial
  have gPoly : g ≤ x^l := by
    calc
      g ≤ g^2 := by nlinarith [mul_nonneg gs.le (sub_nonneg.mpr gGe)]
      _ = g^2 * 1 := by ring
      _ ≤ g^2 * (r*w) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le rGe wGe) (sq_nonneg g)
      _ ≤ x^l := by simpa only [mul_assoc] using poly
  have rep : (s I f n : ℝ) ≤ r := by
    dsimp [r,V19OrderedPublic.repetitionCount]
    exact_mod_cast V19PendingSelection.le_padded (s I f n)
  have sampleLimit : mean I f n (fun _ _ => Q.recorder.sampleCost) ≤ δ^2/(64*(w+1)) := Q.samplingBudget
  have pairLimit : (Q.recorder.T : ℝ) * mean I f n Q.recorder.pair ≤ δ^2/(64*(w+1)) := by
    have small := (lt_of_not_ge fun h => inversionSmall.not_ge (Q.pairExtraction.lower h)).le
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (Q.recorder.T : ℝ))).mp small
  have secondLimit : mean I f n rate ≤ δ^2/(64*(w+1)) := by
    let ε := inversePower n (k+k+(l+1))
    have avg := mean_le I f n ε (inverse_pos n _).le rate
      (fun c j => secondSmall (copy I f c j))
    have size : 64*(w+1)*g^2*(s I f n : ℝ) ≤ x^(l+1) := by
      have inner : (w+1)*(s I f n : ℝ) ≤ (2*w)*r :=
        mul_le_mul (by linarith) rep (by positivity) (by positivity)
      calc
        _ = (64*g^2)*((w+1)*(s I f n : ℝ)) := by ring
        _ ≤ (64*g^2)*((2*w)*r) := mul_le_mul_of_nonneg_left inner (by positivity)
        _ = 128*(g^2*r*w) := by ring
        _ ≤ 128*(x^l) := mul_le_mul_of_nonneg_left poly (by norm_num)
        _ ≤ x^(l+1) := by rw [pow_succ,mul_comm (128 : ℝ)]; exact mul_le_mul_of_nonneg_left xLarge (by positivity)
    have factor : (64*(w+1)*g^2*(s I f n : ℝ))*ε ≤ inversePower n (k+k) :=
      scale_inverse (by positivity) size le_rfl
    have h := mul_le_mul_of_nonneg_right avg (show 0 ≤ 64*(w+1)*g^2 by positivity)
    have combined : (mean I f n rate * (64*(w+1))) * g^2 ≤ inversePower n k ^ 2 := by
      rw [show inversePower n k ^ 2 = inversePower n (k+k) by simp [inversePower,pow_add,pow_two]]
      refine (show (mean I f n rate * (64*(w+1))) * g^2 ≤
        (64*(w+1)*g^2*(s I f n : ℝ))*ε by linear_combination h).trans factor
    apply (le_div_iff₀ (by positivity : 0 < 64*(w+1))).mpr
    dsimp only [δ,delta]
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos gs)).mpr combined
  have tailLimit : (1/2 : ℝ)^(s I f n)/2 ≤ δ/8 := by
    have count := V19Grid.repetitionCount I.wire f n
    change s I f n = _ at count
    have size : 4*g ≤ x^(l+1) := by
      rw [pow_succ]
      calc
        4*g ≤ 4*(x^l) := mul_le_mul_of_nonneg_left gPoly (by norm_num)
        _ ≤ x^l*x := by rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have low : (1/2 : ℝ)^(s I f n) ≤ inversePower n (k+(l+1)) := by
      simpa only [count, Nat.add_assoc] using tailSmall
    have bounded := scale_inverse (by positivity : 0 ≤ 4*g) size low
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    dsimp only [δ,delta]
    apply (le_div_iff₀ gs).mpr
    linear_combination bounded
  have collisionLimit : r*w*(Q.recorder.collision true).toReal ≤ δ^2/2 := by
    exact OwfCommit.scaled_collision (positive I f Q.normal)
      (by dsimp [G,V19OrderedPublic.publicCount,V19PendingSelection.padded]; positivity)
      (by dsimp [V19OrderedPublic.repetitionCount,V19PendingSelection.padded]; positivity)
      (Nat.succ_pos _) Q.polynomial collisionSmall
  let V := Q.valid
  have finite := V19HeavyBindingBound.public_bound I f Q.recorder.circuit n Q.normal Q.recorder.b Q.recorder.ops
    Q.recorder.initial Q.recorder.base (positive I f Q.normal) Q.recorder.reflects sign V.repair
    (fun _ => false) V.rootRead V.pads V.sourceRead V.fingerprint
  have coverage : mean I f n (fun c j => 25/w + Q.recorder.outside c j) =
      mean I f n (fun _ _ => 25/w) + (mean I f n (fun _ _ => Q.recorder.sampleCost) +
        (Q.recorder.T : ℝ)*mean I f n Q.recorder.pair + mean I f n rate) := by
    change mean I f n (fun c j => 25/w + (Q.recorder.sampleCost +
        (Q.recorder.T : ℝ)*Q.recorder.pair c j + rate c j)) = _
    simp only [mean_add,mean_mul]
  have repair : mean I f n (Q.recorder.fullRepair V) = mean I f n (Q.recorder.baseRepair V) +
      w*(mean I f n (fun _ _ => Q.recorder.sampleCost) + (Q.recorder.T : ℝ)*mean I f n Q.recorder.pair +
        mean I f n rate) := by
    have eq : Q.recorder.fullRepair V = fun c j => Q.recorder.baseRepair V c j + w*Q.recorder.outside c j := by
      funext c j
      exact (sub_add_cancel _ _).symm
    rw [eq,mean_add,mean_mul]
    change _ + w*mean I f n (fun c j => Q.recorder.sampleCost +
      (Q.recorder.T : ℝ)*Q.recorder.pair c j + rate c j) = _
    simp only [mean_add,mean_mul]
  change V19OrderedPublic.ordinaryGap I f Q.recorder.circuit n Q.normal sign ≤
    (1/2 : ℝ)^(s I f n)/2 + Real.sqrt (r*w*(Q.recorder.collision true).toReal +
      mean I f n (fun c j => 25/w + Q.recorder.outside c j)/2)/2 +
    2*mean I f n (Q.recorder.fullRepair V) at finite
  rw [coverage,repair] at finite
  have below := finite.trans_lt (allocated_budget δPos δLe ws tailLimit collisionLimit Q.slotsBudget
    sampleLimit pairLimit secondLimit Q.repairBudget)
  have equal := congrArg₂ (·-·) (Q.openingMap.score (Protocol I f) n false)
    (Q.openingMap.score (Protocol I f) n true)
  change (B.openingTest (Protocol I f) a n).signedGap (Protocol I f) n =
    Q.recorder.opening.signedGap (Protocol I f) n at equal
  have whole := V19OrderedPublic.whole_gap I f Q.recorder.circuit n Q.normal sign
  change g*V19OrderedPublic.ordinaryGap I f Q.recorder.circuit n Q.normal sign =
    orient sign (Q.recorder.opening.signedGap (Protocol I f) n) at whole
  rw [equal,← whole,mul_comm]
  exact (lt_div_iff₀ gs).mp below

end NativeLength

namespace Length

variable {I f} {a : B.Attack} {sign : Bool} {k l exponent n : ℕ}
  {attack : F.Attack} {inverter : M.UniformQPT} (Q : Length I f a sign k l exponent n attack inverter)

private theorem below (large : 128 ≤ n+1)
    (collisionSmall : ((F.targetHashGame.experiment attack n) true).toReal ≤ inversePower n (k+k+l+1))
    (inversionSmall : (inversionProbability f (M.run inverter) n).toReal < inversePower n exponent)
    (tailSmall : (1/2 : ℝ)^(SequentialSoundness.logSquaredRounds n) ≤ inversePower n (k+l+1))
    (secondSmall : ∀ i, V19RecordedBindingBound.epsilonFin I f n Q.normal i ≤ inversePower n (k+k+(l+1))) :
    orient sign ((B.openingTest (Protocol I f) a n).signedGap (Protocol I f) n) < inversePower n k :=
  (Length.native I f Q).below large
    (by change (Q.recorder.collision true).toReal ≤ _; rwa [Q.implementsCollision])
    inversionSmall tailSmall secondSmall

end Length

/-- The programs and polynomial exponents are chosen once, before ranging
over security lengths, for each attack, orientation and target inverse power. -/
structure UniformReduction (a : B.Attack) (sign : Bool) (k : ℕ) where
  collisionProgram : F.Attack
  inverter : M.UniformQPT
  sizeExponent : ℕ
  inversionExponent : ℕ
  runs : ∀ᶠ n in atTop, Nonempty (Length I f a sign k sizeExponent inversionExponent n collisionProgram inverter)

/-- A concrete sender/computation model supplies its protocol and reduction
implementations. Statistical hiding and correctness are already theorems of
the wire protocol. -/
structure Implementation (M : ComputationModel d) (B : SenderSemantics) where
  efficient : B.uniformClassicalP (Protocol I f)
  target : NativeTargetHash.ClassicalTargetReduction F M f
  compile : ∀ (a : B.Attack) (sign : Bool) (k : ℕ), Nonempty (UniformReduction I f (M := M) a sign k)

variable {I f}

/-- The external base-target reduction is only used on a single fixed
collision program. The native shift/repetition wrapper is accounted for. -/
private theorem collision_negligible (hf : IsPostQuantumOWF M f)
    (R : NativeTargetHash.ClassicalTargetReduction F M f) (a : F.Attack) :
    Negligible (fun n => F.targetHashGame.experiment a n true) := by
  by_contra h
  obtain ⟨k,frequent⟩ := not_negligible_iff_frequently_inv_pow_le.mp h
  obtain ⟨program,l,bad⟩ := F.hashReduction R a k frequent
  exact (hf.oneWay program).not_frequently_inv_pow_le l bad

theorem collapseBinding (hf : IsPostQuantumOWF M f) (S : Implementation I f M B) :
    CollapseBinding B.execution (Protocol I f) := by
  intro a
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  have both (sign : Bool) : ∀ᶠ n in atTop,
      orient sign ((B.openingTest (Protocol I f) a n).signedGap (Protocol I f) n) < inversePower n k := by
    obtain ⟨P⟩ := S.compile a sign k
    let l := P.sizeExponent
    filter_upwards [P.runs,eventually_ge_atTop (128 : ℕ),
      eventually_toReal_lt (collision_negligible hf S.target P.collisionProgram) (k+k+l+1),
      eventually_toReal_lt (hf.oneWay P.inverter) P.inversionExponent,
      repetition_small (k+l+1),second_small I f (k+k+(l+1))]
      with n reached large col inv tail eps
    obtain ⟨Q⟩ := reached
    exact Q.below (by omega) col.le inv tail.le (eps Q.normal)
  filter_upwards [both false,both true] with n pos neg
  rw [← OwfCommit.ofReal_inversePower]
  apply (ENNReal.ofReal_lt_ofReal_iff (inverse_pos n k)).mpr
  apply abs_lt.mpr
  simp only [orient, Bool.false_eq_true,ite_false,ite_true] at pos neg
  exact ⟨neg_lt.mp neg,pos⟩

/-- The actual public-abort wire protocol, with a uniform native reduction
for each fixed attack and accuracy request. -/
theorem commitment (hf : IsPostQuantumOWF M f) (S : Implementation I f M B) :
    B.uniformClassicalP (Protocol I f) ∧ PerfectlyCorrect (Protocol I f) ∧
      StatisticallyHiding B.execution (Protocol I f) ∧ CollapseBinding B.execution (Protocol I f) :=
  ⟨S.efficient,V19PublicTheorem.perfectlyCorrect I.wire f,V19PublicHiding.statisticallyHiding B I.wire f,
    collapseBinding hf S⟩

/-- Existential commitment statement in a fixed, supplied computation
model, with the external implementation chosen before OWF hardness is used. -/
theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Implementation I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨Protocol I f,commitment hf S⟩

/-- The witness-preserving graph argument and its single compiled simulator
use the same physical stopped commitment. -/
theorem argument {K R} (D : WitnessPreservingReduction K R)
    (hf : IsPostQuantumOWF M f) (S : Implementation I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time := by
  obtain ⟨efficient,correct,hide,bind⟩ := commitment hf S
  exact CertifiedArgument.argument_of_commitment D _ U C N backend honest
    (SourceSimulator.registerClock D backend.clock) efficient correct hide bind

end
end OwfCommit.V19PublicModel
