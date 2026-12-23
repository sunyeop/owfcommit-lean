import V19PooledInverterInstrument
import V19UniformCollisionCost
import PermutationTapeMachine

/-! One independent fair tape drives the two padded selectors.
The finite program executes preparation and then one indexed copy on a live
tape. A generic machine-model closure attaches fair bits to an explicit seed
input, and conditional synthesis errors are averaged before checking preimages. -/
namespace OwfCommit.V19PooledInverterSynthesis

open Filter ProverInstruments V19HeavyParentInstrument V19PooledInverterInstrument
open V19PendingSelection V19ApproximateInverter
open scoped Classical ENNReal
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1400

open private OwfCommit.V19CHVJointOracle.labels_continue OwfCommit.V19CHVJointOracle.labels_pure
  from V19CHVJointOracle
open private OwfCommit.V19CHVGateAssembly.padded from V19CHVGateAssembly
open private OwfCommit.V19HonestTapeCost.Poly OwfCommit.V19HonestTapeCost.Poly.mono
  OwfCommit.V19HonestTapeCost.Poly.mul OwfCommit.V19HonestTapeCost.Poly.add
  OwfCommit.V19HonestTapeCost.Poly.constant OwfCommit.V19HonestTapeCost.Poly.pow from V19HonestTapeCost

abbrev Polynomial (w : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, w n ≤ c * (n+1)^k

private def limit (m : ℕ) (positive : 0 < m) : Bits (Nat.clog 2 m) :=
  (PermutationDecoder.binary _).symm ⟨m-1,
    (Nat.sub_lt positive (by decide : 0 < 1)).trans_le (le_padded m)⟩

private theorem compare_limit (m : ℕ) (positive : 0 < m) (tape : Bits (Nat.clog 2 m)) :
    (PermutationTapeMachine.compare tape (limit m positive)).1 = true ↔
      (PermutationDecoder.binary _ tape).val < m := by
  rw [PermutationTapeMachine.compare_correct, limit, Equiv.apply_symm_apply]
  change _ ≤ m-1 ↔ _
  omega

/-- Decode one selector using the metered Boolean comparison against the
last live rank. Zero-width selectors are handled by the same circuit. -/
def rank (m : ℕ) (positive : 0 < m) (tape : Bits (Nat.clog 2 m)) : Option (Fin m) :=
  if h : (PermutationTapeMachine.compare tape (limit m positive)).1 = true then
    some ⟨(PermutationDecoder.binary _ tape).val, (compare_limit m positive tape).mp h⟩
  else none

theorem rank_eq (m : ℕ) (positive : 0 < m) (tape : Bits (Nat.clog 2 m)) :
    rank m positive tape = decodePosition m (PermutationDecoder.binary _ tape) := by
  by_cases h : (PermutationDecoder.binary _ tape).val < m
  · rw [rank,dite_eq_left ((compare_limit m positive tape).mpr h),decodePosition,dite_eq_left h]
  · rw [rank,dite_eq_right (fun accepted => h ((compare_limit m positive tape).mp accepted)),
      decodePosition,dite_eq_right h]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : V19PublicKey.Index F) (f : FunctionFamily d)

private abbrev cal := V19Grid.schedule I.wire f
private abbrev components (n : ℕ) := (cal I f).componentsPred n+1
private abbrev repetitions (n : ℕ) := (cal I f).repetitionsPred n+1

abbrev width := V19UniformInverterCost.selectorBits I f
abbrev Tape (n : ℕ) := Bits (width I f n)

private def split (n : ℕ) : Tape I f n ≃
    Bits (Nat.clog 2 (components I f n)) × Bits (Nat.clog 2 (repetitions I f n)) :=
  TwoPhaseCommitment.splitTape _ _

/-- Both padded ranges are checked before returning the selected copy. -/
def decode (n : ℕ) (tape : Tape I f n) : Option (Component I f n × Repetition I f n) :=
  let parts := split I f n tape
  (rank (components I f n) (Nat.succ_pos _) parts.1).bind fun c =>
    (rank (repetitions I f n) (Nat.succ_pos _) parts.2).map fun j => (c,j)

/-- Gate count of the two Boolean range comparisons, even when a
padding branch could terminate after the first comparison. -/
def comparisons (n : ℕ) (tape : Tape I f n) : ℕ :=
  let parts := split I f n tape
  (PermutationTapeMachine.compare parts.1 (limit (components I f n) (Nat.succ_pos _))).2 +
  (PermutationTapeMachine.compare parts.2 (limit (repetitions I f n) (Nat.succ_pos _))).2

theorem comparisons_eq (n : ℕ) (tape : Tape I f n) : comparisons I f n tape = 5 * width I f n := by
  unfold comparisons
  simp only [PermutationTapeMachine.compare_gates, V19UniformInverterCost.selectorBits, Nat.mul_add]

/-- The two selector widths are polynomial under the existing public
hash input-width bound. -/
theorem width_polynomial (hash : Polynomial F.input) :
    Polynomial (width I f) := by
  let add := @OwfCommit.V19HonestTapeCost.Poly.add
  let mul := @OwfCommit.V19HonestTapeCost.Poly.mul
  let pow := @OwfCommit.V19HonestTapeCost.Poly.pow
  let mono := @OwfCommit.V19HonestTapeCost.Poly.mono
  let constant := OwfCommit.V19HonestTapeCost.Poly.constant
  have base : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have len : Polynomial (fun n => n) := mono base Nat.le_succ
  have root : Polynomial F.width := mono (mul len hash) fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have copies : Polynomial (fun n => (cal I f).copies.count n) :=
    mono (mul (mul (constant 8) (pow base 6)) (add root (constant 1))) (V19Grid.copiesBound I.wire f)
  exact mono (mul (constant 2) copies) (V19UniformInverterCost.selectorBits_le I f)

/-- A fixed tape either names one copy or returns the ordinary abort
outcome. The local readout receives the original challenge. -/
def tapeRead (read : ∀ n, V19HeavyPooledInversion.Local I f n)
    (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) : PMF (Option (Bits n)) :=
  (decode I f n tape).elim (PMF.pure none) (fun (c,j) => read n c j y)

/-- Drawing a single fixed-width tape implements both public selectors
with their original padded abort weights. -/
theorem tape_average (read : ∀ n, V19HeavyPooledInversion.Local I f n) (n : ℕ) (y : Bits (d n)) :
    (PMF.uniformOfFintype (Tape I f n)).bind (tapeRead I f read n y) =
      V19HeavyPooledInversion.pooled I f read n y := by
  rw [V19UniformInverterCost.pooled_from_bits]
  let first := components I f n
  let second := repetitions I f n
  let C : Bits (Nat.clog 2 first) → Option (Component I f n) :=
    fun a => decodePosition first (PermutationDecoder.binary _ a)
  let R : Bits (Nat.clog 2 second) → Option (Repetition I f n) :=
    fun b => decodePosition second (PermutationDecoder.binary _ b)
  let evaluate (a : Bits (Nat.clog 2 first)) (b : Bits (Nat.clog 2 second)) : PMF (Option (Bits n)) :=
    ((C a).bind fun c => (R b).map (c,·)).elim (PMF.pure none) (fun (c,j) => read n c j y)
  have body (tape : Tape I f n) : tapeRead I f read n y tape =
      evaluate (split I f n tape).1 (split I f n tape).2 := by
    simp only [tapeRead,decode,evaluate,C,R,rank_eq,first,second]
  rw [show tapeRead I f read n y = _ from funext body]
  change (PMF.uniformOfFintype (Tape I f n)).bind ((fun ab => evaluate ab.1 ab.2) ∘ split I f n) = _
  rw [← PMF.bind_map, PermutationDecoder.map_uniform (split I f n), NativeTape.Reader.uniform_pair,
    PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  apply congrArg (PMF.bind _)
  funext a
  change (PMF.uniformOfFintype _).bind (evaluate a) =
    (C a).elim (PMF.pure none) (fun c =>
      (PMF.uniformOfFintype _).bind fun b => (R b).elim (PMF.pure none) (fun j => read n c j y))
  cases h : C a with
  | none => simp [evaluate,h,PMF.bind_const]
  | some c =>
    simp only [evaluate,h,Option.bind_some,Option.elim_some]
    apply congrArg (PMF.bind _)
    funext b
    cases R b <;> rfl

/-- One preparation program and one family of explicit, classically
controlled copies on the same register. -/
structure PreparedCopies where
  dim : ℕ → ℕ
  fresh : ∀ n, State (dim n)
  prepare : ∀ n, Program Unit (dim n)
  copy : ∀ n, Component I f n → Repetition I f n → Bits (d n) → Program (Option (Bits n)) (dim n)

variable {I f}

def PreparedCopies.localProgram (K : PreparedCopies I f)
    (n : ℕ) (c : Component I f n) (j : Repetition I f n) (y : Bits (d n)) :
    Program (Option (Bits n)) (K.dim n) :=
  (K.prepare n).continueWith fun _ => K.copy n c j y

def PreparedCopies.readAt (K : PreparedCopies I f) (n : ℕ) :
    V19HeavyPooledInversion.Local I f n :=
  fun c j y => V19CHVJointOracle.labels (K.localProgram n c j y) (K.fresh n)

/-- Execute preparation only after a valid tape has selected a copy. -/
def PreparedCopies.dispatch (K : PreparedCopies I f)
    (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) : Program (Option (Bits n)) (K.dim n) :=
  (Program.pure (decode I f n tape) (K.dim n)).continueWith fun o =>
    o.elim (Program.pure none _) (fun (c,j) => K.localProgram n c j y)

def PreparedCopies.program (K : PreparedCopies I f) (n : ℕ) (y : Bits (d n)) :
    Program (Option (Bits n)) (K.dim n) :=
  (V19UniformCollision.fairBits (K.dim n) (width I f n)).continueWith (K.dispatch n y)

theorem PreparedCopies.dispatch_law (K : PreparedCopies I f)
    (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) :
    V19CHVJointOracle.labels (K.dispatch n y tape) (K.fresh n) = tapeRead I f K.readAt n y tape := by
  unfold dispatch tapeRead
  rw [OwfCommit.V19CHVJointOracle.labels_continue,Program.run_pure,PMF.pure_bind]
  cases decode I f n tape with
  | none => exact OwfCommit.V19CHVJointOracle.labels_pure _ _
  | some pair => obtain ⟨c,j⟩ := pair; rfl

theorem PreparedCopies.program_law (K : PreparedCopies I f) (n : ℕ) (y : Bits (d n)) :
    V19CHVJointOracle.labels (K.program n y) (K.fresh n) = V19HeavyPooledInversion.pooled I f K.readAt n y := by
  rw [program,OwfCommit.V19CHVJointOracle.labels_continue,V19UniformCollision.fairBits,Program.run_draw,PMF.bind_map]
  change (PMF.uniformOfFintype (Tape I f n)).bind
    (fun tape => V19CHVJointOracle.labels (K.dispatch n y tape) (K.fresh n)) = _
  simp_rw [K.dispatch_law]
  exact tape_average I f K.readAt n y

section Meter

open V19UniformCollisionCost

/-- Per-path cost contains only the fixed tape, the comparisons, and
the preparation and copy actually called after decoding. -/
def PreparedCopies.meter (K : PreparedCopies I f) (n : ℕ) (y : Bits (d n)) (prices : Prices)
    {preparation copyCost : ℕ} (prep : Meter (K.prepare n) preparation)
    (call : ∀ c j, Meter (K.copy n c j y) copyCost) :
    Meter (K.program n y)
      (width I f n * prices.fairBit + ((5 * width I f n + prices.control) + (preparation + copyCost))) := by
  unfold program
  apply (Meter.constant _ (width I f n * prices.fairBit)).thenDo
  intro tape
  unfold dispatch
  have decoder : Meter (Program.pure (decode I f n tape) (K.dim n)) (5 * width I f n + prices.control) :=
    ⟨fun _ => comparisons I f n tape + prices.control, fun _ => by rw [comparisons_eq]⟩
  apply decoder.thenDo
  intro outcome
  cases outcome with
  | none => exact (Meter.constant _ 0).enlarge (Nat.zero_le _)
  | some pair =>
    obtain ⟨c,j⟩ := pair
    exact prep.thenDo (fun _ => call c j)

/-- The finite controller adds only polynomial selection work to
polynomial preparation and selected-copy budgets. -/
theorem controller_polynomial (prices : Prices) (hash : Polynomial F.input)
    {preparation copyCost : ℕ → ℕ} (prep : Polynomial preparation)
    (call : Polynomial copyCost) :
    Polynomial (fun n => width I f n * prices.fairBit +
      ((5 * width I f n + prices.control) + (preparation n + copyCost n))) := by
  let constant := OwfCommit.V19HonestTapeCost.Poly.constant
  let mul := @OwfCommit.V19HonestTapeCost.Poly.mul
  let add := @OwfCommit.V19HonestTapeCost.Poly.add
  have coins := width_polynomial I f hash
  exact add (mul coins (constant prices.fairBit))
    (add (add (mul (constant 5) coins) (constant prices.control)) (add prep call))

end Meter

section Uniform

/-- The original computational model is closed under prefixing a
polynomial fair tape to an explicitly supplied extra input. Its law is
generic in the tape width and the supplied code. -/
structure FairInput (M : ComputationModel d)
    (Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n)) where
  sample : ∀ w, Polynomial w → (Augmented w).UniformQPT → M.UniformQPT
  run_sample : ∀ w poly u n y,
    M.run (sample w poly u) n y =
      (PMF.uniformOfFintype (Bits (w n))).bind
        (fun tape => (Augmented w).run u n ((TwoPhaseCommitment.splitTape (d n) (w n)).symm (y,tape)))

variable {M : ComputationModel d} {Augmented : (w : ℕ → ℕ) → ComputationModel (fun n => d n + w n)}

def tapeInput (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) : Bits (d n + width I f n) :=
  (TwoPhaseCommitment.splitTape (d n) (width I f n)).symm (y,tape)

/-- The explicit-tape compiler only needs a selected-copy approximation
and ordinary classical abort on rejected tapes. -/
theorem PreparedCopies.dispatch_close (K : PreparedCopies I f)
    (n : ℕ) (y : Bits (d n)) (tape : Tape I f n) (actual : PMF (Option (Bits n))) (ε : ℝ)
    (nonneg : 0 ≤ ε) (reject : decode I f n tape = none → actual = PMF.pure none)
    (selected : ∀ c j, decode I f n tape = some (c,j) → Close (K.readAt n c j y) actual ε) :
    Close (V19CHVJointOracle.labels (K.dispatch n y tape) (K.fresh n)) actual ε := by
  rw [K.dispatch_law,tapeRead]
  cases h : decode I f n tape with
  | none =>
    rw [reject h]
    intro test
    simpa using nonneg
  | some pair =>
    obtain ⟨c,j⟩ := pair
    exact selected c j h

private theorem local_score (ideal actual : ∀ n, V19HeavyPooledInversion.Local I f n) (n : ℕ)
    (c : Component I f n) (j : Repetition I f n) (ε : ℝ)
    (close : ∀ y, Close (ideal n c j y) (actual n c j y) ε) :
    (V19HeavyPooledInversion.experiment (f n) (ideal n c j) true).toReal ≤
      (V19HeavyPooledInversion.experiment (f n) (actual n c j) true).toReal + ε := by
  let check (x : Bits n) : Option (Bits n) → Bool
    | none => false
    | some z => decide (f n z = f n x)
  have error := V19ApproximateInverter.bind (PMF.uniformOfFintype (Bits n))
    (fun x => V19ApproximateInverter.readout (close (f n x)) (check x)) id
  change |((V19HeavyPooledInversion.experiment (f n) (ideal n c j)).map id true).toReal -
    ((V19HeavyPooledInversion.experiment (f n) (actual n c j)).map id true).toReal| ≤ ε at error
  rw [PMF.map_id,PMF.map_id] at error
  linarith [(abs_le.mp error).2]

/-- An exact explicit-input implementation yields the original Synthesis
interface. The machine is constructed with generic fair-input closure.
The local score premise follows from errors on actual copy readouts. -/
def synthesisOfExactTape (R : FairInput M Augmented)
    (widthBound : Polynomial (width I f))
    (ideal : ∀ n, V19HeavyPooledInversion.Local I f n)
    (K : ℕ → Instruments I f) (code : ℕ → (Augmented (width I f)).UniformQPT)
    (exec : ∀ t, ∀ᶠ n in atTop, ∀ y tape,
      (Augmented (width I f)).run (code t) n (tapeInput n y tape) =
        tapeRead I f (K t).readAt n y tape)
    (error : ∀ t, ∀ᶠ n in atTop, ∀ c j y,
      Close (ideal n c j y) ((K t).readAt n c j y) (inversePower n t)) :
    Synthesis M ideal where
  compiled := K
  machine t := R.sample (width I f) widthBound (code t)
  runs t := (exec t).mono fun n execute y => by
    rw [R.run_sample,(K t).pooled_law,← tape_average]
    apply congrArg (PMF.bind _)
    funext tape
    exact execute y tape
  localScore t := (error t).mono fun n close c j =>
    local_score ideal (K t).readAt n c j _ (close c j)

private theorem pooled_close (ideal actual : ∀ n, V19HeavyPooledInversion.Local I f n) (n : ℕ) (y : Bits (d n))
    (ε : ℝ) (positive : 0 ≤ ε) (close : ∀ c j, Close (ideal n c j y) (actual n c j y) ε) :
    Close (V19HeavyPooledInversion.pooled I f ideal n y) (V19HeavyPooledInversion.pooled I f actual n y) ε := by
  apply OwfCommit.V19CHVGateAssembly.padded _ _ _ positive
  intro c
  exact OwfCommit.V19CHVGateAssembly.padded _ _ _ positive (close c)

private theorem precision_sum (n t : ℕ) (large : 1 ≤ n) :
    inversePower n (t+1) + inversePower n (t+1) ≤ inversePower n t := by
  let x : ℝ := ↑(n+1)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ n+1 by omega)
  have pos : 0 < x := by linarith
  change (x⁻¹)^(t+1) + (x⁻¹)^(t+1) ≤ (x⁻¹)^t
  have mul : 2 * (x⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ pos,one_mul]
    exact hx
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left mul (show 0 ≤ (x⁻¹)^t by positivity)]

/-- For each fixed precision, compile only the explicit-tape controlled
body. Prepare and run one copy, then prepend the independent fair tape.
Two conditional error budgets at the next precision suffice. -/
def implementation (R : FairInput M Augmented)
    (widthBound : Polynomial (width I f))
    (ideal : ∀ n, V19HeavyPooledInversion.Local I f n)
    (K : ℕ → PreparedCopies I f) (code : ℕ → (Augmented (width I f)).UniformQPT)
    (localError : ∀ t, ∀ᶠ n in atTop, ∀ c j y,
      Close (ideal n c j y) ((K t).readAt n c j y) (inversePower n t))
    (bodyError : ∀ t, ∀ᶠ n in atTop, ∀ y tape,
      Close (V19CHVJointOracle.labels ((K t).dispatch n y tape) ((K t).fresh n))
        ((Augmented (width I f)).run (code t) n (tapeInput n y tape)) (inversePower n t)) :
    V19PrecisionInverter.Implementation M f (V19HeavyPooledInversion.pooled I f ideal) where
  machine t := R.sample (width I f) widthBound (code (t+1))
  score t := by
    let s := t+1
    filter_upwards [localError s,bodyError s,eventually_ge_atTop 1] with n localClose bodyClose large
    have dist (y : Bits (d n)) :
        Close (V19HeavyPooledInversion.pooled I f ideal n y)
          (M.run (R.sample (width I f) widthBound (code s)) n y) (inversePower n t) := by
      have first := pooled_close ideal (K s).readAt n y (inversePower n s)
        (V19PublicModelAsymptotic.inverse_pos n s).le (fun c j => localClose c j y)
      have second : Close (V19HeavyPooledInversion.pooled I f (K s).readAt n y)
          (M.run (R.sample (width I f) widthBound (code s)) n y) (inversePower n s) := by
        rw [R.run_sample,← tape_average]
        apply V19ApproximateInverter.bind
        intro tape
        rw [← (K s).dispatch_law]
        exact bodyClose y tape
      intro test
      have a := first test
      have b := second test
      have triangle := abs_add_le
        (((V19HeavyPooledInversion.pooled I f ideal n y).map test true).toReal -
          ((V19HeavyPooledInversion.pooled I f (K s).readAt n y).map test true).toReal)
        (((V19HeavyPooledInversion.pooled I f (K s).readAt n y).map test true).toReal -
          ((M.run (R.sample (width I f) widthBound (code s)) n y).map test true).toReal)
      rw [sub_add_sub_cancel] at triangle
      exact triangle.trans ((add_le_add a b).trans (precision_sum n t large))
    have score := V19ApproximateInverter.inversion_error f
      (V19HeavyPooledInversion.pooled I f ideal) (M.run (R.sample (width I f) widthBound (code s)))
      n (inversePower n t) dist
    linarith [(abs_le.mp score).2]

/-- When the prepared copies already define the ideal law, only the
selected copy and the ordinary rejection branch must be registered at
each fixed precision. -/
def implementationOfIndexed (R : FairInput M Augmented)
    (widthBound : Polynomial (width I f)) (K : PreparedCopies I f)
    (code : ℕ → (Augmented (width I f)).UniformQPT)
    (reject : ∀ t, ∀ᶠ n in atTop, ∀ y tape, decode I f n tape = none →
      (Augmented (width I f)).run (code t) n (tapeInput n y tape) = PMF.pure none)
    (selected : ∀ t, ∀ᶠ n in atTop, ∀ y tape c j, decode I f n tape = some (c,j) →
      Close (K.readAt n c j y) ((Augmented (width I f)).run (code t) n (tapeInput n y tape))
        (inversePower n t)) :
    V19PrecisionInverter.Implementation M f (V19HeavyPooledInversion.pooled I f K.readAt) where
  machine t := R.sample (width I f) widthBound (code t)
  score t := by
    filter_upwards [reject t,selected t] with n abort live
    have output (y : Bits (d n)) : Close (V19HeavyPooledInversion.pooled I f K.readAt n y)
        (M.run (R.sample (width I f) widthBound (code t)) n y) (inversePower n t) := by
      rw [R.run_sample,← tape_average]
      apply V19ApproximateInverter.bind
      intro tape
      rw [← K.dispatch_law]
      exact K.dispatch_close n y tape _ _ (V19PublicModelAsymptotic.inverse_pos n t).le
        (abort y tape) (live y tape)
    have score := V19ApproximateInverter.inversion_error f
      (V19HeavyPooledInversion.pooled I f K.readAt) (M.run (R.sample (width I f) widthBound (code t)))
      n (inversePower n t) output
    linarith [(abs_le.mp score).2]

end Uniform
end
end OwfCommit.V19PooledInverterSynthesis
