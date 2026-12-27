import OwfCommit.Binding.Reduction.PublicModel
import OwfCommit.Trees.HonestTapeCost

/-! Implement the two numerical recording budgets by an explicit
power-of-two choice of the native root and source stop counts. -/
namespace OwfCommit.PublicModelSchedule

open Filter NativeSenderOpening PublicHashKey PublicModel
open PendingSelection (padded le_padded)
open scoped Classical
noncomputable section

open private OwfCommit.PublicModel.A OwfCommit.PublicModel.Protocol OwfCommit.PublicModel.G
  OwfCommit.PublicModel.J OwfCommit.PublicModel.s OwfCommit.PublicModel.slots
  OwfCommit.PublicModel.mean OwfCommit.PublicModel.delta OwfCommit.PublicModel.allocation
  OwfCommit.PublicModel.mean_le from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.ProtocolGrid.depth_power_le from OwfCommit.Trees.ProtocolGrid
open private OwfCommit.HonestTapeCost.Poly OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul OwfCommit.HonestTapeCost.Poly.pow
  OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev publicCount := OwfCommit.PublicModel.G I f
private abbrev repetitions := OrderedPublic.repetitionCount I f
private abbrev copies := OwfCommit.PublicModel.s I f
private abbrev sourceSlots := OwfCommit.PublicModel.slots I f
private abbrev mean := OwfCommit.PublicModel.mean I f

/-- Choose the public tape for the genuine source slots with no rejected
uniform draw. Padded slots are ordinary inert slots of the native recorder. -/
def paddedSlots (n : ℕ) : ℕ := padded (sourceSlots I f n)

private abbrev scale (n k : ℕ) := (publicCount I f n)^2 * (n+1)^(k+k)

/-- Root stopping uses a uniform bit tape of this power-of-two size. -/
def trials (n k : ℕ) : ℕ := padded (200 * repetitions I f n * scale I f n k + 1)

/-- Source stopping uses a fresh power-of-two tape large enough to absorb
both the slot padding and the root's outside-repair multiplier. -/
def stops (n k : ℕ) : ℕ := padded (64 * (trials I f n k+1) * repetitions I f n * paddedSlots I f n *
  sourceSlots I f n * scale I f n k + 1)

private theorem copies_le (n : ℕ) : copies I f n ≤ repetitions I f n := le_padded _

private theorem scale_eq (n k : ℕ) :
    (OwfCommit.PublicModel.delta I f n k)^2 = 1/(scale I f n k : ℝ) := by
  let z := (↑(n+1) : ℝ)
  let g := (publicCount I f n : ℝ)
  have gz : g ≠ 0 := by dsimp [g,publicCount,OwfCommit.PublicModel.G,OrderedPublic.publicCount]; positivity
  have zz : z ≠ 0 := by dsimp [z]; positivity
  change (((z⁻¹)^k)/g)^2 = 1/(scale I f n k : ℝ)
  rw [show (scale I f n k : ℝ) = g^2*z^(k+k) by simp only [scale,g,z,Nat.cast_mul,Nat.cast_pow]]
  rw [pow_add, inv_pow]
  field_simp

theorem slots_budget (n k : ℕ) :
    mean I f n (fun _ _ => 25/(trials I f n k : ℝ)) ≤ (OwfCommit.PublicModel.delta I f n k)^2/8 := by
  let W := (trials I f n k : ℝ)
  let z := (scale I f n k : ℝ)
  have wp : 0 < W := by dsimp [W,trials,padded]; positivity
  have zp : 0 < z := by dsimp [z,scale,publicCount,OwfCommit.PublicModel.G,OrderedPublic.publicCount]; positivity
  have length : (200 * (copies I f n : ℝ)) * z ≤ W := by
    have lower := (Nat.le_add_right (200 * repetitions I f n * scale I f n k) 1).trans
      (le_padded (200 * repetitions I f n * scale I f n k + 1))
    have step : 200 * copies I f n * scale I f n k ≤ trials I f n k :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (copies_le I f n))).trans lower
    change (200 * (copies I f n : ℝ)) * (scale I f n k : ℝ) ≤ (trials I f n k : ℝ)
    have real : ((200 * copies I f n * scale I f n k : ℕ) : ℝ) ≤ trials I f n k := by exact_mod_cast step
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using real
  apply (OwfCommit.PublicModel.mean_le I f n (25/W) (by positivity) _ (fun _ _ => le_rfl)).trans
  rw [scale_eq,show (copies I f n : ℝ)*(25/W) = ((copies I f n : ℝ)*25)/W by ring,div_div]
  apply (div_le_div_iff₀ wp (by positivity : 0 < z*8)).mpr
  linear_combination length

theorem sampling_budget (n k : ℕ) :
    mean I f n (fun _ _ => (paddedSlots I f n : ℝ) * sourceSlots I f n / (stops I f n k : ℝ)) ≤
      OwfCommit.PublicModel.allocation I f n k (trials I f n k) := by
  let W := (trials I f n k : ℝ)
  let T := (stops I f n k : ℝ)
  let z := (scale I f n k : ℝ)
  let cost := (paddedSlots I f n : ℝ) * sourceSlots I f n
  have tp : 0 < T := by dsimp [T,stops,padded]; positivity
  have zp : 0 < z := by dsimp [z,scale,publicCount,OwfCommit.PublicModel.G,OrderedPublic.publicCount]; positivity
  have length : 64*(W+1)*(copies I f n : ℝ)*cost*z ≤ T := by
    let C := 64*(trials I f n k+1)*repetitions I f n*paddedSlots I f n*sourceSlots I f n*scale I f n k
    have lower : C ≤ stops I f n k := (Nat.le_add_right C 1).trans (le_padded (C+1))
    have step : 64*(trials I f n k+1)*copies I f n*paddedSlots I f n*sourceSlots I f n*scale I f n k ≤
        stops I f n k :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (copies_le I f n))))).trans lower
    let w₀ := trials I f n k
    let a := copies I f n
    let p := paddedSlots I f n
    let s₀ := sourceSlots I f n
    let z₀ := scale I f n k
    change 64*(w₀+1)*a*p*s₀*z₀ ≤ _ at step
    have real : ((64*(w₀+1)*a*p*s₀*z₀ : ℕ) : ℝ) ≤ (stops I f n k : ℝ) := by exact_mod_cast step
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at real
    change (64 : ℝ)*((w₀ : ℝ)+1)*a*((p : ℝ)*s₀)*z₀ ≤ (stops I f n k : ℝ)
    linear_combination real
  apply (OwfCommit.PublicModel.mean_le I f n (cost/T) (by dsimp [cost]; positivity) _ (fun _ _ => le_rfl)).trans
  change (copies I f n : ℝ)*(cost/T) ≤ (OwfCommit.PublicModel.delta I f n k)^2/(64*(W+1))
  rw [scale_eq,show (copies I f n : ℝ)*(cost/T) = ((copies I f n : ℝ)*cost)/T by ring,div_div]
  apply (div_le_div_iff₀ tp (by positivity : 0 < z*(64*(W+1)))).mpr
  linear_combination length

private abbrev Poly := OwfCommit.HonestTapeCost.Poly

private theorem padded_poly {a : ℕ → ℕ} (h : Poly a) (pos : ∀ n, 0 < a n) :
    Poly (fun n => padded (a n)) :=
  OwfCommit.HonestTapeCost.Poly.mono (OwfCommit.HonestTapeCost.Poly.mul
    (OwfCommit.HonestTapeCost.Poly.constant 2) h) (fun n => ShiftedTargetHash.paddedSize_le_twice (pos n))

/-- All the stop counts, including their public padding and the root
collision scale, are polynomial when the base hash input length is. -/
theorem polynomial (hashInput : Poly F.input) (k : ℕ) :
    ∃ l : ℕ, ∀ᶠ n in atTop,
      (publicCount I f n)^2 * repetitions I f n * trials I f n k ≤ (n+1)^l ∧
      stops I f n k ≤ (n+1)^l ∧ paddedSlots I f n ≤ (n+1)^l := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let pow := @OwfCommit.HonestTapeCost.Poly.pow
  let mono := @OwfCommit.HonestTapeCost.Poly.mono
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have x : Poly (fun n => n+1) := ⟨1,1, by simp⟩
  have base : Poly (fun n => n) := mono x Nat.le_succ
  have root : Poly F.width := mono (mul base hashInput) fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have clock : Poly (fun n => SequentialSoundness.logSquaredRounds n) :=
    mono (pow x 2) SequentialSoundness.logSquaredRounds_le
  have rep : Poly (repetitions I f) := padded_poly
    (mono clock (fun n => (ProtocolGrid.repetitionCount I.wire f n).le)) (fun _ => Nat.succ_pos _)
  have count : Poly (fun n => (OwfCommit.PublicModel.A I f).copies.count n) :=
    mono (mul (mul (constant 8) (pow x 6)) (add root (constant 1))) (ProtocolGrid.copiesBound I.wire f)
  have Jbound : Poly (OwfCommit.PublicModel.J I f) := mono count fun n => by
    change (OwfCommit.PublicModel.J I f n) ≤ (OwfCommit.PublicModel.J I f n)*(copies I f n)
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have publicPoly : Poly (publicCount I f) := padded_poly Jbound (fun _ => Nat.succ_pos _)
  have levels : Poly (fun n => 7^ThresholdParameters.depth n) := mono (pow (mul (constant 2) x) 3) fun n => by
    calc
      _ ≤ 8^ThresholdParameters.depth n := Nat.pow_le_pow_left (by decide) _
      _ = (2^ThresholdParameters.depth n)^3 := by rw [show (8 : ℕ) = 2^3 from rfl, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (OwfCommit.ProtocolGrid.depth_power_le n) _
  have source : Poly (sourceSlots I f) := mono (mul (add root (constant 1)) levels) fun n => by
    change ((ProtocolGrid.schedule I.wire f).inputPred n+1)*7^ThresholdParameters.depth n ≤ _
    rw [ProtocolGrid.inputPred_eq]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le ..))
  have pad : Poly (paddedSlots I f) := padded_poly source fun n => by
    change 0 < ((_ : ℕ)+1)*7^ThresholdParameters.depth n
    positivity
  have scalePoly : Poly (fun n => scale I f n k) := mul (pow publicPoly 2) (pow x (k+k))
  have W : Poly (fun n => trials I f n k) := padded_poly
    (add (mul (mul (constant 200) rep) scalePoly) (constant 1)) (fun _ => Nat.succ_pos _)
  have T : Poly (fun n => stops I f n k) := padded_poly
    (add (mul (mul (mul (mul (mul (constant 64) (add W (constant 1))) rep) pad) source) scalePoly)
      (constant 1)) (fun _ => Nat.succ_pos _)
  obtain ⟨c,l,h⟩ := add (add (mul (mul (pow publicPoly 2) rep) W) T) pad
  refine ⟨l+1,?_⟩
  filter_upwards [eventually_ge_atTop c] with n large
  have all := (h n).trans (show c*(n+1)^l ≤ (n+1)^(l+1) by
    rw [pow_succ,mul_comm c]; exact Nat.mul_le_mul_left _ (large.trans (Nat.le_succ n)))
  dsimp only at all
  exact ⟨by omega,by omega,by omega⟩

variable {M : ComputationModel d} {B : SenderSemantics}

/-- The measured execution for one length, with the prescribed trial count, stopping range
and padded slots. Bounds for slot selection and source sampling follow from the
schedule. -/
structure Length (a : B.Attack) (sign : Bool) (k exponent n : ℕ)
    (attack : F.Attack) (inverter : M.UniformQPT) where
  normal : (OwfCommit.PublicModel.A I f).normal n = true
  recorder : Recorder I f n normal sign
  valid : recorder.Valid
  scheduled : recorder.W = trials I f n k ∧ recorder.T = stops I f n k ∧ recorder.padded = paddedSlots I f n
  openingMap : OpeningRepresentation.Map recorder.opening (B.openingTest (OwfCommit.PublicModel.Protocol I f) a n)
  implementsCollision : recorder.collision = F.targetHashGame.experiment attack n
  pairExtraction : PublicModel.Extraction f (M.run inverter) n (mean I f n recorder.pair)
    (OwfCommit.PublicModel.allocation I f n k recorder.W / (recorder.T : ℝ)) (inversePower n exponent)
  repairBudget : mean I f n (recorder.baseRepair valid) ≤ OwfCommit.PublicModel.delta I f n k/16

def Length.toPublic {a : B.Attack} {sign : Bool} {k exponent n : ℕ} {attack : F.Attack} {inverter : M.UniformQPT}
    (Q : Length I f a sign k exponent n attack inverter) (l : ℕ)
    (polynomial : (publicCount I f n)^2 * repetitions I f n * trials I f n k ≤ (n+1)^l) :
    PublicModel.Length I f a sign k l exponent n attack inverter where
  normal := Q.normal
  recorder := Q.recorder
  valid := Q.valid
  openingMap := Q.openingMap
  implementsCollision := Q.implementsCollision
  polynomial := by rw [Q.scheduled.1]; exact polynomial
  slotsBudget := by rw [Q.scheduled.1]; exact slots_budget I f n k
  samplingBudget := by
    unfold Recorder.sampleCost
    rw [Q.scheduled.1,Q.scheduled.2.1,Q.scheduled.2.2]
    exact sampling_budget I f n k
  pairExtraction := Q.pairExtraction
  repairBudget := Q.repairBudget

/-- One attack and one inverter implement all sufficiently large
lengths at the scheduled recorder parameters. -/
structure Uniform (a : B.Attack) (sign : Bool) (k : ℕ) where
  collisionProgram : F.Attack
  inverter : M.UniformQPT
  inversionExponent : ℕ
  runs : ∀ᶠ n in atTop, Nonempty (Length I f a sign k inversionExponent n collisionProgram inverter)

structure Implementation (M : ComputationModel d) (B : SenderSemantics) where
  efficient : B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f)
  target : NativeTargetHash.ClassicalTargetReduction F M f
  hashInput : Poly F.input
  compile : ∀ (a : B.Attack) (sign : Bool) (k : ℕ), Nonempty (Uniform I f (M := M) a sign k)

/-- The native numerical schedule supplies both sampling budgets and
the eventual polynomial factor of the public collision reduction. -/
def Implementation.toPublic (S : Implementation I f M B) : PublicModel.Implementation I f M B where
  efficient := S.efficient
  target := S.target
  compile a sign k := by
    obtain ⟨u⟩ := S.compile a sign k
    obtain ⟨l,h⟩ := polynomial I f S.hashInput k
    refine ⟨⟨u.collisionProgram,u.inverter,l,u.inversionExponent,?_⟩⟩
    filter_upwards [u.runs,h] with n run poly
    obtain ⟨Q⟩ := run
    exact ⟨Q.toPublic I f l poly.1⟩

theorem commitment (hf : IsPostQuantumOWF M f) (S : Implementation I f M B) :
    B.uniformClassicalP (OwfCommit.PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.PublicModel.Protocol I f) ∧
      CollapseBinding B.execution (OwfCommit.PublicModel.Protocol I f) :=
  PublicModel.commitment hf (S.toPublic I f)

omit I f in
theorem commitment_of_construction (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Implementation I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.PublicModel.Protocol I f,commitment I f hf S⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R)
    (hf : IsPostQuantumOWF M f) (S : Implementation I f M B)
    (U : ProverInstruments.Family R)
    (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet}
    (backend : GuessCircuitCost.Backend N G (OwfCommit.PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  PublicModel.argument D hf (S.toPublic I f) U C N backend honest

end
end OwfCommit.PublicModelSchedule
