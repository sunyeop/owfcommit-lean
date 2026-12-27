import OwfCommit.Arguments.Graph.CycleOrdering
import OwfCommit.Arguments.Graph.GraphWire
import OwfCommit.Arguments.Graph.HonestChallenge
import OwfCommit.Quantum.InstrumentCollection
import OwfCommit.Quantum.InstrumentComposition
import OwfCommit.Quantum.InstrumentDilation
import OwfCommit.Arguments.Permutations.PermutationDecoder
import OwfCommit.Simulation.RewindCircuit
import OwfCommit.Simulation.SequentialVerifier
import OwfCommit.Quantum.TranscriptInstrument

/-!
# Statistical simulation from the private two-phase circuit

The round outputs come from the private schedule. The realization assumptions
identify the preparation and the matched responses with the measured matrix
experiment. The repeated verifier views and their scores then follow from
executing the schedule on the verifier and reference.
-/

namespace OwfCommit.VerifiedSimulation

open ClassicalInteraction HamiltonianProtocol Matrix MatrixGuess MatrixSessionHybrid
open VerifierSimulation SequentialSoundness PermutationSampling
open scoped ComplexOrder InnerProductSpace MatrixOrder

noncomputable section

private def score {k : ℕ} (T ρ : Operator k) : ℝ := (T * ρ).trace.re

private theorem score_nonneg {k : ℕ} {T ρ : Operator k} (hT : T.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ score T ρ := by
  let B := CFC.sqrt ρ
  have h : (T * ρ).trace = (Bᴴ * T * B).trace := by
    rw [← RewindCircuit.sqrt_factor ρ hρ, ← Matrix.mul_assoc]
    exact Matrix.trace_mul_cycle _ _ _
  change 0 ≤ (T * ρ).trace.re
  rw [h]
  exact (Complex.nonneg_iff.mp (hT.conjTranspose_mul_mul_same B).trace_nonneg).1

private theorem score_le_trace {k : ℕ} {T ρ : Operator k}
    (hT : (1-T).PosSemidef) (hρ : ρ.PosSemidef) : score T ρ ≤ ρ.trace.re := by
  have h := score_nonneg hT hρ
  simpa only [score, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using h

private theorem score_sum {k : ℕ} {α : Type*} (T : Operator k) (s : Finset α) (f : α → Operator k) :
    score T (∑ i ∈ s, f i) = ∑ i ∈ s, score T (f i) := by
  simp only [score, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem score_smul {k : ℕ} (T ρ : Operator k) (s : ℝ) :
    score T (s • ρ) = s * score T ρ := by
  simp only [score, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private theorem score_add {k : ℕ} (T ρ σ : Operator k) :
    score T (ρ + σ) = score T ρ + score T σ := by
  simp only [score, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

def asDensity {d r : ℕ} (ρ : Operator (d*r)) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    Density d r where
  matrix := ρ.submatrix finProdFinEquiv finProdFinEquiv
  positive := hρ.submatrix _
  normalized := (finProdFinEquiv.sum_comp (fun i => ρ i i)).trans htrace

@[simp] theorem flatten_asDensity {d r : ℕ} (ρ : Operator (d*r))
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    jointToOperator (asDensity ρ hρ htrace).matrix = ρ := by
  ext i j
  change ρ (finProdFinEquiv (finProdFinEquiv.symm i))
    (finProdFinEquiv (finProdFinEquiv.symm j)) = ρ i j
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private def average {k : ℕ} {α : Type*} [Fintype α] (μ : PMF α)
    (output : α → Operator k) : Operator k :=
  ∑ a, (μ a).toReal • output a

private theorem score_average {k : ℕ} {α : Type*} [Fintype α] (T : Operator k)
    (μ : PMF α) (output : α → Operator k) :
    score T (average μ output) = expectation μ (fun a => score T (output a)) := by
  simp only [average, score_sum, score_smul, expectation]

@[simp] private theorem flatten_sum {d r : ℕ} {α : Type*} (s : Finset α)
    (f : α → JointOperator d r) :
    jointToOperator (∑ a ∈ s, f a) = ∑ a ∈ s, jointToOperator (f a) := by
  ext i j : 1
  simp only [jointToOperator, Matrix.submatrix_apply, Matrix.sum_apply]

@[simp] private theorem flatten_smul {d r : ℕ} (a : ℝ) (ρ : JointOperator d r) :
    jointToOperator (a • ρ) = a • jointToOperator ρ := rfl

namespace Plan

variable {n m d r k : ℕ} {Protocol : BitProtocol} {History : Type}

private def withoutTest (D : MatrixSessionHybrid.Plan Protocol n m d r History) :
    MatrixSessionHybrid.Plan Protocol n m d r History :=
  {D with test := fun _ _ => 0, test_range := fun _ _ => ⟨le_rfl, zero_le_one⟩}

/-- The unnormalized output matrix of the measured session tree. -/
private def output (D : MatrixSessionHybrid.Plan Protocol n m d r History)
    (leaf : History → Density d r → Operator k) (bits : Fin m → Bool) :
    List (Fin m) → History → Density d r → Operator k
  | [], history, ρ => leaf history ρ
  | i :: rest, history, ρ =>
    ∑ u : Label Protocol n (D.receiver i history ρ),
      terminalMass Protocol n (D.receiver i history ρ) (bits i) (D.retained i) u •
        (if MatrixSessionHybrid.PublicTrace.aborted u.val then leaf (D.advance i history u.val) (D.afterState i history ρ u)
          else output D leaf bits rest (D.advance i history u.val) (D.afterState i history ρ u))

private theorem score_output (D : MatrixSessionHybrid.Plan Protocol n m d r History)
    (leaf : History → Density d r → Operator k) (T : Operator k)
    (hT : ∀ history ρ, score T (leaf history ρ) = D.test history ρ)
    (bits : Fin m → Bool) (rest : List (Fin m)) (history : History) (ρ : Density d r) :
    score T (output (withoutTest D) leaf bits rest history ρ) = D.run bits rest history ρ := by
  induction rest generalizing history ρ with
  | nil => exact hT _ _
  | cons i rest ih =>
    rw [output, score_sum, MatrixSessionHybrid.Plan.run_cons]
    apply Finset.sum_congr rfl
    intro u _
    rw [score_smul]
    congr 1
    let next := D.advance i history u.val
    let state := D.afterState i history ρ u
    let stopped := MatrixSessionHybrid.PublicTrace.aborted u.val
    change score T (if stopped then leaf next state else output (withoutTest D) leaf bits rest next state) =
      if stopped then D.test next state else D.run bits rest next state
    by_cases hb : stopped = true
    · simpa only [ite_eq_left hb] using hT next state
    · simpa only [ite_eq_right hb] using ih next state

private theorem compiled_output {Ω : Type} [Fintype Ω]
    (D : MatrixSessionHybrid.Plan Protocol n m d r History)
    (leaf : History → Density d r → Operator (d*r)) (finish : History → Instrument Ω d)
    (z : Ω) (hleaf : ∀ history ρ, jointToOperator ((finish history).branch z ρ.matrix) = leaf history ρ)
    (bits : Fin m → Bool) (rest : List (Fin m)) (history : History) (ρ : Density d r) :
    jointToOperator ((TranscriptInstrument.compile D bits rest history finish).branch z ρ.matrix) =
      output (withoutTest D) leaf bits rest history ρ := by
  induction rest generalizing history ρ with
  | nil => simpa only [TranscriptInstrument.compile_nil, output] using hleaf history ρ
  | cons i rest ih =>
    rw [TranscriptInstrument.compile_branch_cons, flatten_sum, output]
    apply Finset.sum_congr rfl
    intro u _
    rw [flatten_smul]
    congr 1
    let next := D.advance i history u.val
    let state := D.afterState i history ρ u
    let stopped := MatrixSessionHybrid.PublicTrace.aborted u.val
    change jointToOperator (if stopped then (finish next).branch z state.matrix else
      (TranscriptInstrument.compile D bits rest next finish).branch z state.matrix) =
      if stopped then leaf next state else output (withoutTest D) leaf bits rest next state
    by_cases hb : stopped = true
    · simpa only [ite_eq_left hb] using hleaf next state
    · simpa only [ite_eq_right hb] using ih next state

end Plan

/-- Terminal answer and abort programs for one common pre-challenge verifier. -/
structure Replies {P n h d r} (pre : HonestChallenge.Strategy P n h d r) where
  full : Relabeling h → (C : Cycle h) → CycleTapes P n C → pre.History → Instrument Unit d
  cycle : (C : Cycle h) → CycleTapes P n C → pre.History → Instrument Unit d
  abortView : pre.History → Instrument Unit d

namespace Replies

variable {P n h d r} {pre : HonestChallenge.Strategy P n h d r}

private def play {d r : ℕ} (I : Instrument Unit d) (ρ : JointOperator d r) : JointOperator d r :=
  I.branch () ρ

@[simp] private theorem play_trace {d r : ℕ} (I : Instrument Unit d) (ρ : JointOperator d r) :
    (play I ρ).trace = ρ.trace := by
  simpa only [Fintype.sum_unique, play] using I.sum_branch_trace ρ

private def output (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) (ρ : Density d r) :
    JointOperator d r :=
  let abort := A.abortView hist.1
  let I := pre.challenge hist.1
  if hist.2 then
    match guess with
    | none => 0
    | some _ => play abort ρ.matrix
  else
    match guess with
    | none => play (A.cycle C tapes hist.1) (I.branch (some true) ρ.matrix)
    | some π => play (A.full π C tapes hist.1) (I.branch (some false) ρ.matrix) +
        play abort (I.branch none ρ.matrix)

private theorem output_pos (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) (ρ : Density d r) :
    (A.output guess C tapes hist ρ).PosSemidef := by
  have hp (I : Instrument Unit d) {σ : JointOperator d r} (hσ : σ.PosSemidef) :
      (play I σ).PosSemidef := I.branch_pos () hσ
  cases ha : hist.2 <;> cases guess
  · simpa only [output, ha, Bool.false_eq_true, ite_false] using
      hp (A.cycle C tapes hist.1) ((pre.challenge hist.1).branch_pos (some true) ρ.positive)
  · rename_i π
    simpa only [output, ha, Bool.false_eq_true, ite_false] using
      (hp (A.full π C tapes hist.1) ((pre.challenge hist.1).branch_pos (some false) ρ.positive)).add
        (hp (A.abortView hist.1) ((pre.challenge hist.1).branch_pos none ρ.positive))
  · simp [output, ha, Matrix.PosSemidef.zero]
  · simpa [output, ha] using hp (A.abortView hist.1) ρ.positive

private theorem output_trace (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) (ρ : Density d r) :
    (A.output guess C tapes hist ρ).trace.re = pre.score guess.isNone hist ρ := by
  cases ha : hist.2 <;> cases guess <;>
    simp [output, HonestChallenge.Strategy.score, ha, ρ.normalized, Matrix.trace_add, add_comm]

private def leaf (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) (ρ : Density d r) :
    Operator (d*r) := jointToOperator (A.output guess C tapes hist ρ)

private theorem leaf_range (A : Replies pre) (guess : Option (Relabeling h))
    (T : Operator (d*r)) (hT : T.PosSemidef) (hC : (1-T).PosSemidef)
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) (ρ : Density d r) :
    score T (A.leaf guess C tapes hist ρ) ∈ Set.Icc 0 1 := by
  have hp : (A.leaf guess C tapes hist ρ).PosSemidef :=
    jointToOperator_pos (A.output_pos guess C tapes hist ρ)
  refine ⟨score_nonneg hT hp, (score_le_trace hC hp).trans ?_⟩
  rw [leaf, trace_jointToOperator, A.output_trace]
  exact ((pre.engine guess.isNone).range C tapes hist ρ).2

private def tested (A : Replies pre) (guess : Option (Relabeling h)) (T : Operator (d*r))
    (hT : T.PosSemidef) (hC : (1-T).PosSemidef) : Engine P n h d r :=
  pre.withTest (fun C tapes hist ρ => score T (A.leaf guess C tapes hist ρ)) (A.leaf_range guess T hT hC)

private def measure (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (graph : Graph h) (ρ : Density d r) : Operator (d*r) :=
  let E := pre.engine guess.isNone
  Plan.output (Plan.withoutTest (E.plan C tapes)) (A.leaf guess C tapes) (fun i => graph ((edgeOrder h).get i))
    (List.finRange (entries h)) (E.start C tapes) ρ

private theorem score_measure (A : Replies pre) (guess : Option (Relabeling h))
    (T : Operator (d*r)) (hT : T.PosSemidef) (hC : (1-T).PosSemidef)
    (C : Cycle h) (tapes : CycleTapes P n C) (graph : Graph h) (ρ : Density d r) :
    score T (A.measure guess C tapes graph ρ) = (A.tested guess T hT hC).evaluate C tapes graph ρ :=
  Plan.score_output ((A.tested guess T hT hC).plan C tapes) (A.leaf guess C tapes) T
    (fun _ _ => rfl) _ _ _ _

private def restrict (C : Cycle h) (t : TapeVector P n h) : CycleTapes P n C := fun e => t e.val

private def fullOutput (A : Replies pre) (graph : Graph h) (ρ : Density d r) (π : Relabeling h) :
    Operator (d*r) :=
  average (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    A.measure (some π) Finset.univ (restrict Finset.univ t) (relabelGraph π graph) ρ

private def cycleOutput (A : Replies pre) (graph : Graph h) (ρ : Density d r) (C : Cycle h) :
    Operator (d*r) :=
  average (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    A.measure none C (restrict C t) graph ρ

/-- The honest output averages the two complementary response events with
the uniform honest relabeling and independent commitment tapes. -/
def realOutput (A : Replies pre) (graph : Graph h) (order : Relabeling h) (ρ : Density d r) :
    Operator (d*r) :=
  average (PMF.uniformOfFintype (Relabeling h)) (A.fullOutput graph ρ) +
  average (PMF.uniformOfFintype (Relabeling h)) fun π =>
    A.cycleOutput (relabelGraph π graph) ρ (relabelCycle π (orderedCycle order))

/-- Before amplification, the simulator's successful branch uses a fair guess
and the bounded tape sampler for both permutations. -/
def matchedOutput (A : Replies pre) (graph : Graph h) (ρ : Density d r) : Operator (d*r) :=
  (1/2 : ℝ) • (average (PermutationDecoder.fromBits h n) (A.fullOutput graph ρ) +
    average (PermutationDecoder.fromBits h n) (fun π => let C := orderedCycle π
      A.cycleOutput (fun e => decide (e ∈ C)) ρ C))

private def responseGame (A : Replies pre) (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (ρ : Density d r)
    (T : Operator (d*r)) (hT : T.PosSemidef) (hc : (1-T).PosSemidef) : MatrixGuess.Game P n h d r where
  graph := graph
  order := order
  witness := contains
  initial := ρ
  zero π := A.tested (some π) T hT hc
  one := A.tested none T hT hc

private theorem score_realOutput (A : Replies pre) (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (ρ : Density d r)
    (T : Operator (d*r)) (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    score T (A.realOutput graph order ρ) = (A.responseGame graph order contains ρ T hT hc).real := by
  rw [realOutput, score_add, MatrixGuess.Game.real, MatrixGuess.Game.honestOne_eq_expectation,
    MatrixGuess.Game.zeroExact]
  simp only [score_average, fullOutput, cycleOutput, A.score_measure _ _ hT hc, responseGame]
  rfl

private theorem score_matchedOutput (A : Replies pre) (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (ρ : Density d r)
    (T : Operator (d*r)) (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    score T (A.matchedOutput graph ρ) =
      (A.responseGame graph order contains ρ T hT hc).matched (PermutationDecoder.unrank h) (Equiv.refl _) := by
  have eq := (A.responseGame graph order contains ρ T hT hc).twice_matched
    (PermutationDecoder.unrank h) (Equiv.refl _)
  rw [matchedOutput, score_smul, score_add]
  have hhalf := congrArg (fun x : ℝ => (1/2 : ℝ) * x) eq
  rw [show (1/2 : ℝ) * (2 * (A.responseGame graph order contains ρ T hT hc).matched
    (PermutationDecoder.unrank h) (Equiv.refl _)) =
      (A.responseGame graph order contains ρ T hT hc).matched (PermutationDecoder.unrank h) (Equiv.refl _)
    by ring] at hhalf
  rw [hhalf]
  simp only [score_average, fullOutput, cycleOutput, A.score_measure _ _ hT hc,
    PermutationDecoder.fromBits_law, MatrixGuess.Game.sampledZero, MatrixGuess.Game.sampledCycle,
    MatrixGuess.Game.cycleScore, responseGame]
  rfl

private theorem measure_trace (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (graph : Graph h) (ρ : Density d r) :
    score 1 (A.measure guess C tapes graph ρ) = (pre.engine guess.isNone).evaluate C tapes graph ρ :=
  Plan.score_output ((pre.engine guess.isNone).plan C tapes) (A.leaf guess C tapes) 1
    (fun hist x => by
      change score 1 (A.leaf guess C tapes hist x) = pre.score guess.isNone hist x
      simpa only [score, leaf, Matrix.one_mul, trace_jointToOperator] using A.output_trace guess C tapes hist x)
    _ _ _ _

private theorem matchedOutput_trace (A : Replies pre) (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (ρ : Density d r) :
    (A.matchedOutput graph ρ).trace.re =
      (pre.game graph order contains ρ).matched (PermutationDecoder.unrank h) (Equiv.refl _) := by
  rw [show (A.matchedOutput graph ρ).trace.re = score 1 (A.matchedOutput graph ρ) by simp [score]]
  have eq := (pre.game graph order contains ρ).twice_matched (PermutationDecoder.unrank h) (Equiv.refl _)
  rw [matchedOutput, score_smul, score_add]
  have hhalf := congrArg (fun x : ℝ => (1/2 : ℝ) * x) eq
  rw [show (1/2 : ℝ) * (2 * (pre.game graph order contains ρ).matched
    (PermutationDecoder.unrank h) (Equiv.refl _)) =
      (pre.game graph order contains ρ).matched (PermutationDecoder.unrank h) (Equiv.refl _)
    by ring] at hhalf
  rw [hhalf]
  simp only [score_average, fullOutput, cycleOutput, A.measure_trace, PermutationDecoder.fromBits_law,
    MatrixGuess.Game.sampledZero, MatrixGuess.Game.sampledCycle,
    MatrixGuess.Game.cycleScore, HonestChallenge.Strategy.game]
  rfl

private def failure (d : ℕ) : Instrument Unit d where
  rank _ := d
  kraus _ j := Matrix.single (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin d) j 1
  complete := by
    simp only [Fintype.sum_unique, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, mul_one, Matrix.sum_single_one]

open InstrumentComposition in
/-- Measure the challenge and write the response before dropping the transcript
labels. On abort the verifier keeps its actual abort view. A remaining
mismatch emits the fixed failure view. -/
private def measuredReply (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) : Instrument Bool d :=
  let failed := mark false (failure d)
  if hist.2 then
    match guess with
    | none => mark false (A.abortView hist.1)
    | some _ => mark true (A.abortView hist.1)
  else thenBranch (pre.challenge hist.1) fun c =>
    match guess, c with
    | none, some true => mark true (A.cycle C tapes hist.1)
    | none, none => mark false (A.abortView hist.1)
    | some π, some false => mark true (A.full π C tapes hist.1)
    | some _, none => mark true (A.abortView hist.1)
    | _, _ => failed

private theorem measuredReply_matched (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (hist : pre.Context) (ρ : Density d r) :
    (A.measuredReply guess C tapes hist).branch true ρ.matrix = A.output guess C tapes hist ρ := by
  cases ha : hist.2 <;> cases guess <;>
    simp [measuredReply, output, play, ha, InstrumentComposition.thenBranch_branch,
      InstrumentComposition.mark_branch, Fintype.sum_option, add_comm]

private def measuredTrial (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (graph : Graph h) : Instrument Bool d :=
  let E := pre.engine guess.isNone
  TranscriptInstrument.compile (E.plan C tapes) (fun i => graph ((edgeOrder h).get i))
    (List.finRange (entries h)) (E.start C tapes) (A.measuredReply guess C tapes)

private theorem measuredTrial_matched (A : Replies pre) (guess : Option (Relabeling h))
    (C : Cycle h) (tapes : CycleTapes P n C) (graph : Graph h) (ρ : Density d r) :
    jointToOperator ((A.measuredTrial guess C tapes graph).branch true ρ.matrix) =
      A.measure guess C tapes graph ρ :=
  Plan.compiled_output ((pre.engine guess.isNone).plan C tapes) (A.leaf guess C tapes)
    (A.measuredReply guess C tapes) true
    (fun hist ρ => congrArg jointToOperator (A.measuredReply_matched guess C tapes hist ρ)) _ _ _ _

private def measuredFull (A : Replies pre) (graph : Graph h) (π : Relabeling h) : Instrument Bool d :=
  InstrumentComposition.mix (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    A.measuredTrial (some π) Finset.univ (restrict Finset.univ t) (relabelGraph π graph)

private def measuredCycle (A : Replies pre) (graph : Graph h) (C : Cycle h) : Instrument Bool d :=
  InstrumentComposition.mix (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    A.measuredTrial none C (restrict C t) graph

private theorem measuredFull_matched (A : Replies pre) (graph : Graph h)
    (π : Relabeling h) (ρ : Density d r) :
    jointToOperator ((A.measuredFull graph π).branch true ρ.matrix) = A.fullOutput graph ρ π := by
  simp only [measuredFull, fullOutput, InstrumentComposition.mix_branch, flatten_sum,
    flatten_smul, measuredTrial_matched, average]

private theorem measuredCycle_matched (A : Replies pre) (graph : Graph h)
    (C : Cycle h) (ρ : Density d r) :
    jointToOperator ((A.measuredCycle graph C).branch true ρ.matrix) = A.cycleOutput graph ρ C := by
  simp only [measuredCycle, cycleOutput, InstrumentComposition.mix_branch, flatten_sum,
    flatten_smul, measuredTrial_matched, average]

private def fullFamily (A : Replies pre) (graph : Graph h) (μ : PMF (Relabeling h)) : Instrument Bool d :=
  InstrumentComposition.mix μ (A.measuredFull graph)

private theorem fullFamily_matched (A : Replies pre) (graph : Graph h)
    (μ : PMF (Relabeling h)) (ρ : Density d r) :
    jointToOperator ((A.fullFamily graph μ).branch true ρ.matrix) = average μ (A.fullOutput graph ρ) := by
  simp only [fullFamily, InstrumentComposition.mix_branch, flatten_sum, flatten_smul, measuredFull_matched, average]

private def cycleFamily (A : Replies pre) (μ : PMF (Relabeling h)) (graphs : Relabeling h → Graph h)
    (cycles : Relabeling h → Cycle h) : Instrument Bool d :=
  InstrumentComposition.mix μ fun π => A.measuredCycle (graphs π) (cycles π)

private theorem cycleFamily_matched (A : Replies pre) (μ : PMF (Relabeling h))
    (graphs : Relabeling h → Graph h) (cycles : Relabeling h → Cycle h) (ρ : Density d r) :
    jointToOperator ((A.cycleFamily μ graphs cycles).branch true ρ.matrix) =
      average μ (fun π => A.cycleOutput (graphs π) ρ (cycles π)) := by
  simp only [cycleFamily, InstrumentComposition.mix_branch, flatten_sum, flatten_smul,
    measuredCycle_matched, average]

/-- The witness-free bounded-sampler experiment, with false for a mismatch. -/
def samplerInstrument (A : Replies pre) (graph : Graph h) : Instrument Bool d :=
  let μ := PermutationDecoder.fromBits h n
  InstrumentComposition.mix (PMF.uniformOfFintype Bool) fun g => if g then
    A.cycleFamily μ (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
    else A.fullFamily graph μ

theorem samplerInstrument_matched (A : Replies pre) (graph : Graph h) (ρ : Density d r) :
    jointToOperator ((A.samplerInstrument graph).branch true ρ.matrix) = A.matchedOutput graph ρ := by
  rw [samplerInstrument, InstrumentComposition.mix_branch, flatten_sum, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, flatten_smul, fullFamily_matched, cycleFamily_matched,
    matchedOutput, PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
    Nat.cast_ofNat, ENNReal.toReal_ofNat, smul_add, one_div]
  rw [add_comm]

private def honestBranch (A : Replies pre) (graph : Graph h) (C : Cycle h) (b : Bool) : Instrument Bool d :=
  let μ := PMF.uniformOfFintype (Relabeling h)
  if b then A.cycleFamily μ (fun π => relabelGraph π graph) (fun π => relabelCycle π C)
  else A.fullFamily graph μ

private theorem honestBranch_sum (A : Replies pre) (graph : Graph h) (order : Relabeling h) (ρ : Density d r) :
    jointToOperator (∑ b, (A.honestBranch graph (orderedCycle order) b).branch true ρ.matrix) =
      A.realOutput graph order ρ := by
  rw [flatten_sum, Fintype.sum_bool]
  simp only [honestBranch, Bool.false_eq_true, ite_false, ite_true,
    fullFamily_matched, cycleFamily_matched, realOutput]
  rw [add_comm]

private theorem honestBranch_trace (A : Replies pre) (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (ρ : Density d r) :
    (∑ b, (A.honestBranch graph (orderedCycle order) b).branch true ρ.matrix).trace = 1 := by
  let out := ∑ b, (A.honestBranch graph (orderedCycle order) b).branch true ρ.matrix
  have hpos : out.PosSemidef := Matrix.posSemidef_sum _ fun b _ =>
    (A.honestBranch graph (orderedCycle order) b).branch_pos true ρ.positive
  have realScore : score (1 : Operator (d*r)) (jointToOperator out) = 1 := by
    rw [show jointToOperator out = A.realOutput graph order ρ from A.honestBranch_sum graph order ρ]
    -- Both returned outputs preserve the trace of their respective challenge branches.
    rw [realOutput, score_add]
    simp only [score_average, fullOutput, cycleOutput, A.measure_trace]
    have hOne := pre.real_eq_one graph order contains ρ
    rw [MatrixGuess.Game.real, MatrixGuess.Game.honestOne_eq_expectation, MatrixGuess.Game.zeroExact] at hOne
    exact hOne
  apply Complex.ext
  · simpa only [score, Matrix.one_mul, trace_jointToOperator, Complex.one_re] using realScore
  · change out.trace.im = (1 : ℂ).im
    simpa only [Complex.one_im] using (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm

/-- Collect the two complementary honest challenge outputs into the
trace-preserving real verifier channel. The matrices use the supplied cycle.
The existence of an ordering is used only to certify completeness. -/
def honestInstrument {P n h d} {pre : HonestChallenge.Strategy P n h d 1} (A : Replies pre)
    (graph : Graph h) (C : Cycle h) (orderExists : ∃ order, orderedCycle order = C)
    (contains : Contains graph C) :
    Instrument Unit d :=
  InstrumentCollection.collect (A.honestBranch graph C) (fun _ => true) (by
    obtain ⟨order, rfl⟩ := orderExists
    exact A.honestBranch_trace graph order contains)

private def strategyAt (pre : HonestChallenge.Strategy P n h d r) (r' : ℕ) :
    HonestChallenge.Strategy P n h d r' where
  History := pre.History
  start := pre.start
  step := pre.step
  advance := pre.advance
  challenge := pre.challenge

/-- Change only the external reference used to analyze the verifier program. -/
def atReference (A : Replies pre) (r' : ℕ) : Replies (strategyAt pre r') where
  full := A.full
  cycle := A.cycle
  abortView := A.abortView

@[simp] private theorem measuredTrial_reference (A : Replies pre) (r' : ℕ)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C) (graph : Graph h) :
    (A.atReference r').measuredTrial guess C tapes graph = A.measuredTrial guess C tapes graph := by
  unfold measuredTrial
  apply TranscriptInstrument.compile_congr <;> rfl

@[simp] private theorem honestBranch_reference (A : Replies pre) (r' : ℕ)
    (graph : Graph h) (C : Cycle h) (b : Bool) :
    (A.atReference r').honestBranch graph C b = A.honestBranch graph C b := by
  rfl

@[simp] theorem samplerInstrument_reference (A : Replies pre) (r' : ℕ) (graph : Graph h) :
    (A.atReference r').samplerInstrument graph = A.samplerInstrument graph := by
  rfl

theorem honestInstrument_real {P n h d r} {pre : HonestChallenge.Strategy P n h d 1} (A : Replies pre)
    (graph : Graph h) (C : Cycle h) (orderExists : ∃ order, orderedCycle order = C)
    (contains : Contains graph C) (order : Relabeling h) (hOrder : orderedCycle order = C)
    (ρ : Density d r) :
    jointToOperator ((A.honestInstrument graph C orderExists contains).branch () ρ.matrix) =
      (A.atReference r).realOutput graph order ρ := by
  unfold honestInstrument
  rw [InstrumentCollection.collect_branch]
  simpa only [hOrder, honestBranch_reference] using (A.atReference r).honestBranch_sum graph order ρ

private def permutationBranches (A : Replies pre) (graph : Graph h) (C : Cycle h)
    (π : Relabeling h) (b : Bool) : Instrument Bool d :=
  if b then A.measuredCycle (relabelGraph π graph) (relabelCycle π C) else A.measuredFull graph π

private theorem permutationBranches_view (A : Replies pre) (graph : Graph h) (C : Cycle h)
    (π : Relabeling h) (ρ : Density d r) :
    jointToOperator (∑ b, (A.permutationBranches graph C π b).branch true ρ.matrix) =
      A.fullOutput graph ρ π + A.cycleOutput (relabelGraph π graph) ρ (relabelCycle π C) := by
  rw [flatten_sum, Fintype.sum_bool]
  simp only [permutationBranches, Bool.false_eq_true, ite_false, ite_true,
    measuredFull_matched, measuredCycle_matched, add_comm]

private theorem permutationBranches_total (A : Replies pre) (graph : Graph h) (C : Cycle h)
    (valid : IsCycle C) (contains : Contains graph C) (π : Relabeling h) (ρ : Density d r) :
    (∑ b, (A.permutationBranches graph C π b).branch true ρ.matrix).trace = 1 := by
  let out := ∑ b, (A.permutationBranches graph C π b).branch true ρ.matrix
  have hpos : out.PosSemidef := Matrix.posSemidef_sum _ fun b _ =>
    (A.permutationBranches graph C π b).branch_pos true ρ.positive
  let order := CycleOrdering.chooseOrder h C
  have hor : orderedCycle order = C := CycleOrdering.chooseOrder_eq h C valid
  have hcontains : Contains graph (orderedCycle order) := by rwa [hor]
  have hOne := pre.honestScores_sum graph order hcontains ρ π
  have realScore : score (1 : Operator (d*r)) (jointToOperator out) = 1 := by
    rw [show jointToOperator out = _ from A.permutationBranches_view graph C π ρ, score_add]
    simp only [fullOutput, cycleOutput, score_average, A.measure_trace]
    rw [← hor]
    exact hOne
  apply Complex.ext
  · simpa only [score, Matrix.one_mul, trace_jointToOperator, Complex.one_re] using realScore
  · change out.trace.im = (1 : ℂ).im
    simpa only [Complex.one_im] using (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm

/-- Use the same supplied relabeling for either challenge outcome. Both
challenge branches exhaust the one honest execution. -/
def honestAtPermutation {P n h d} {pre : HonestChallenge.Strategy P n h d 1} (A : Replies pre)
    (graph : Graph h) (C : Cycle h) (valid : IsCycle C) (contains : Contains graph C)
    (π : Relabeling h) : Instrument Unit d :=
  InstrumentCollection.collect (A.permutationBranches graph C π) (fun _ => true)
    (A.permutationBranches_total graph C valid contains π)

/-- The actual honest channel samples one relabeling with bounded fair-bit sampling. -/
def sampledHonestInstrument {P n h d} {pre : HonestChallenge.Strategy P n h d 1} (A : Replies pre)
    (graph : Graph h) (C : Cycle h) (valid : IsCycle C) (contains : Contains graph C) :
    Instrument Unit d :=
  InstrumentComposition.mix (PermutationDecoder.fromBits h n)
    (A.honestAtPermutation graph C valid contains)

private theorem honestAtPermutation_view {P n h d r} {pre : HonestChallenge.Strategy P n h d 1}
    (A : Replies pre) (graph : Graph h) (C : Cycle h) (valid : IsCycle C) (contains : Contains graph C)
    (π : Relabeling h) (ρ : Density d r) :
    jointToOperator ((A.honestAtPermutation graph C valid contains π).branch () ρ.matrix) =
      (A.atReference r).fullOutput graph ρ π +
        (A.atReference r).cycleOutput (relabelGraph π graph) ρ (relabelCycle π C) := by
  rw [honestAtPermutation, InstrumentCollection.collect_branch]
  exact (A.atReference r).permutationBranches_view graph C π ρ

/-- Tested error from the bounded sampler, for the full joint honest output.
The sum of the two challenge outputs is a normalized channel for each
fixed permutation, so the bound incurs the sampler error once. -/
theorem sampledHonest_gap {P n h d r} {pre : HonestChallenge.Strategy P n h d 1} (A : Replies pre)
    (graph : Graph h) (C : Cycle h) (valid : IsCycle C) (contains : Contains graph C)
    (orderExists : ∃ order, orderedCycle order = C) (ρ : Density d r) (T : Operator (d*r))
    (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(T * jointToOperator ((A.sampledHonestInstrument graph C valid contains).branch () ρ.matrix)).trace.re -
      (T * jointToOperator ((A.honestInstrument graph C orderExists contains).branch () ρ.matrix)).trace.re| ≤
        (1/2 : ℝ)^n := by
  let order := CycleOrdering.chooseOrder h C
  have hor : orderedCycle order = C := CycleOrdering.chooseOrder_eq h C valid
  let I := A.honestAtPermutation graph C valid contains
  let f (π : Relabeling h) := score T (jointToOperator ((I π).branch () ρ.matrix))
  have hrange (π : Relabeling h) : f π ∈ Set.Icc 0 1 := by
    have hp : (jointToOperator ((I π).branch () ρ.matrix)).PosSemidef :=
      jointToOperator_pos ((I π).branch_pos () ρ.positive)
    refine ⟨score_nonneg hT hp, (score_le_trace hc hp).trans ?_⟩
    have htrace : ((I π).branch () ρ.matrix).trace = ρ.matrix.trace := play_trace (I π) ρ.matrix
    rw [trace_jointToOperator, htrace, ρ.normalized, Complex.one_re]
  change |score T (jointToOperator ((A.sampledHonestInstrument graph C valid contains).branch () ρ.matrix)) -
    score T (jointToOperator ((A.honestInstrument graph C orderExists contains).branch () ρ.matrix))| ≤ _
  have hs : score T (jointToOperator ((A.sampledHonestInstrument graph C valid contains).branch () ρ.matrix)) =
      expectation (PermutationDecoder.fromBits h n) f := by
    rw [sampledHonestInstrument, InstrumentComposition.mix_branch, flatten_sum]
    simp only [flatten_smul, score_sum, score_smul, expectation, f, I]
  have he : score T (jointToOperator ((A.honestInstrument graph C orderExists contains).branch () ρ.matrix)) =
      expectation (PMF.uniformOfFintype (Relabeling h)) f := by
    rw [A.honestInstrument_real graph C orderExists contains order hor, realOutput, score_add]
    simp only [score_average, f, I, A.honestAtPermutation_view graph C valid contains, score_add,
      hor, expectation, mul_add, Finset.sum_add_distrib]
  rw [hs, he]
  exact PermutationDecoder.score_bound h n f hrange

end Replies

/-- The adaptive verifier's wire operations for one round. The saved commitment
transcripts supply the honest openings on either challenge. -/
structure WireLogic (P : BitProtocol) (n h d : ℕ) where
  pre : HonestChallenge.Strategy P n h d 1
  commitments : pre.History → Commitments h
  deliver : pre.History → Message → Instrument Unit d
  abortView : pre.History → Instrument Unit d

def WireLogic.replies {P n h d} (W : WireLogic P n h d) (graph : Graph h) : Replies W.pre where
  full π C tapes hist :=
    let allTapes (e : Edge h) : Bits (P.senderCoins n) :=
      if he : e ∈ C then tapes ⟨e, he⟩ else fun _ => false
    W.deliver hist (GraphWire.encode (.full (fullAnswer P n graph π allTapes (W.commitments hist))))
  cycle C tapes hist :=
    W.deliver hist (GraphWire.encode (.cycle (cycleAnswer P n C tapes (W.commitments hist))))
  abortView := W.abortView

/-- Measured endpoints of one round, independently of the final verifier test.
The matched state keeps the weight of the successful guess. -/
structure RoundRealization (P : BitProtocol) (n : ℕ) (X : TrueInput)
    (real : Instrument Unit X.privateDim) (simulated : RewindCircuit.Circuit X.privateDim) where
  order : Relabeling X.vertices
  witness_eq : orderedCycle order = X.witness
  pre : HonestChallenge.Strategy P n X.vertices X.privateDim X.referenceDim
  replies : Replies pre
  real_eq : ∀ ρ : Density X.privateDim X.referenceDim,
    jointToOperator (real.branch () ρ.matrix) = replies.realOutput X.graph order ρ
  matched_eq : ∀ ρ : Density X.privateDim X.referenceDim,
    simulated.matchedOutput (jointToOperator ρ.matrix) = replies.matchedOutput X.graph ρ

namespace RoundRealization

open RepeatedChannels RewindCircuit

variable {P n X real simulated} (D : RoundRealization P n X real simulated)

private theorem contains : Contains X.graph (orderedCycle D.order) :=
  by simpa only [D.witness_eq] using X.containsCycle

private theorem balanceEq (ρ : Density X.privateDim X.referenceDim) :
    (D.pre.game X.graph D.order D.contains ρ).matched (PermutationDecoder.unrank X.vertices) (Equiv.refl _) =
      simulated.matchProbability (jointToOperator ρ.matrix) := by
  rw [← simulated.matchedOutput_trace_re, D.matched_eq]
  exact (D.replies.matchedOutput_trace X.graph D.order D.contains ρ).symm

theorem referenceChannel_eq {d : ℕ} (C : Circuit d) (r : ℕ) :
    liftPrivate (ofInstrument C.instrument) r = C.referenceChannel r := rfl

/-- The simulated score is the Born rule for the executed rewind. Only the
measured forward endpoints are supplied as interface equalities. -/
def toRoundCircuit (ρ T : Operator (X.privateDim*X.referenceDim)) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) (hT : T.PosSemidef) (hc : (1-T).PosSemidef) :
    GraphSimulation.RoundCircuit P n X
      (score T ((liftPrivate (ofInstrument real) X.referenceDim).apply ρ))
      (score T ((liftPrivate (ofInstrument simulated.instrument) X.referenceDim).apply ρ)) := by
  let d := X.privateDim
  let r := X.referenceDim
  let p := d*r
  let density := asDensity ρ hρ htrace
  refine {
    aux := (d*r)*p
    work := ((d*simulated.workspace)*r)*p
    J := simulated.J r p
    test := simulated.P r p
    projective := simulated.P_projective r p
    x := purify ρ hρ
    unit := purify_norm ρ hρ htrace
    F := simulated.effect p T
    contraction := simulated.effect_contract p T hT hc
    balance := ?_
    response := PermutationDecoder.evaluation
      (D.replies.responseGame X.graph D.order D.contains density T hT hc) rfl D.witness_eq
    matchScore := ?_
    realScore := ?_
    output := ?_ }
  · intro y hy
    let reduced := densityOf (d := d*r) (p := p) y
    have hrt : reduced.trace = 1 := by
      rw [show reduced = densityOf (d := d*r) (p := p) y by rfl, densityOf_trace, hy]
      norm_num
    let Q : Density d r := asDensity reduced (densityOf_pos y) hrt
    refine ⟨PermutationDecoder.evaluation (D.pre.game X.graph D.order D.contains Q) rfl D.witness_eq,
      ?_, D.pre.real_eq_one X.graph D.order D.contains Q⟩
    change (D.pre.game _ _ _ Q).matched (PermutationDecoder.unrank _) (Equiv.refl _) = _
    rw [D.balanceEq Q, show jointToOperator Q.matrix = reduced from flatten_asDensity ..]
    exact simulated.matchProbability_pure r p y
  · change (D.replies.responseGame _ _ _ density T hT hc).matched (PermutationDecoder.unrank _) (Equiv.refl _) = _
    rw [← D.replies.score_matchedOutput X.graph D.order D.contains density T hT hc,
      ← D.matched_eq density, show jointToOperator density.matrix = ρ from flatten_asDensity ..]
    exact simulated.matchedBorn ρ T hρ
  · change (D.replies.responseGame _ _ _ density T hT hc).real =
      score T ((liftPrivate (ofInstrument real) r).apply ρ)
    rw [← D.replies.score_realOutput X.graph D.order D.contains density T hT hc, ← D.real_eq density,
      ← liftPrivate_apply_instrument, show jointToOperator density.matrix = ρ from flatten_asDensity ..]
  · rw [referenceChannel_eq]
    exact simulated.purifiedBorn ρ T hρ

end RoundRealization

/-- The simulator receives the public graph and verifier program. Its
per-round instruction is the private rewind circuit itself. -/
structure Programs where
  Verifier : Type
  Simulator : Type
  compile : Verifier → Simulator
  realRound : Verifier → BitProtocol → (n h : ℕ) → Graph h → Cycle h → (d : ℕ) →
    Fin (logSquaredRounds n) → Instrument Unit d
  rewindRound : Simulator → BitProtocol → (n h : ℕ) → Graph h → (d : ℕ) →
    Fin (logSquaredRounds n) → RewindCircuit.Circuit d

def Programs.schedule (B : Programs) : SequentialVerifier.Schedule where
  Verifier := B.Verifier
  Simulator := B.Simulator
  compile := B.compile
  real := B.realRound
  simulated S P n h G d i := (B.rewindRound S P n h G d i).instrument

structure Implementation (P : BitProtocol) where
  programs : Programs
  realize : ∀ A n (X : TrueInput) i,
    RoundRealization P n X
      (programs.realRound A P n X.vertices X.graph X.witness X.privateDim i)
      (programs.rewindRound (programs.compile A) P n X.vertices X.graph X.privateDim i)

namespace Implementation

open RepeatedChannels

variable {P : BitProtocol} (S : Implementation P)

def toRepeated : RepeatedChannels.Simulation S.programs.schedule.model P where
  toPrograms := S.programs.schedule.programs P
  output := S.programs.schedule.output P
  localCircuit A n X i hi T hT hc := by
    let L := S.programs.schedule.programs P
    let E := L.experiment A n X
    have hlen : E.length = logSquaredRounds n := L.length_experiment A n X
    let j : Fin (logSquaredRounds n) := ⟨i, hlen ▸ hi⟩
    let real := S.programs.realRound A P n X.vertices X.graph X.witness X.privateDim j
    let simulated := S.programs.rewindRound (S.programs.compile A) P n X.vertices X.graph X.privateDim j
    have hRound : E.rounds[i]'hi = PrivatePair.lift X.referenceDim (real, simulated.instrument) := by
      simp [E, RepeatedChannels.Programs.experiment, Experiment.ofInstruments, L,
        SequentialVerifier.Schedule.programs, Programs.schedule, real, simulated, j]
    change Nonempty (GraphSimulation.RoundCircuit P n X
      (E.roundScore i hi T false) (E.roundScore i hi T true))
    unfold Experiment.roundScore
    rw [hRound]
    exact ⟨(S.realize A n X j).toRoundCircuit (E.prefixState i) T (E.prefixState_pos i)
      (E.prefixState_trace i) hT hc⟩

def toSimulation : GraphSimulation.Simulation S.programs.schedule.model P := S.toRepeated.toSimulation

theorem secure {B : SenderSemantics} (hHide : StatisticallyHiding B.execution P) :
    S.programs.schedule.model.StatisticalSimulation P :=
  S.toSimulation.toRealization.secure hHide

end Implementation

/-- Supply adaptive wire operations for all padded rounds. The simulator's
program depends on the graph and the verifier program. -/
structure NativePrograms where
  Verifier : Type
  round : Verifier → (P : BitProtocol) → (n h : ℕ) → Graph h → (d : ℕ) →
    Fin (logSquaredRounds n) → WireLogic P n h d

namespace NativePrograms

variable (A : NativePrograms)

def exactRealRound (V : A.Verifier) (P : BitProtocol) (n h : ℕ) (graph : Graph h) (C : Cycle h)
    (d : ℕ) (i : Fin (logSquaredRounds n)) : Instrument Unit d := by
  letI : Decidable (Contains graph C) := by unfold Contains; infer_instance
  exact if valid : IsCycle C ∧ Contains graph C then
    ((A.round V P n h graph d i).replies graph).honestInstrument graph C
      ⟨CycleOrdering.chooseOrder h C, CycleOrdering.chooseOrder_eq h C valid.1⟩ valid.2
    else SequentialVerifier.identity d

/-- The private measured program under the bounded sampler, including the wire
response and the fixed mismatch output. -/
def matchedInstrument (V : A.Verifier) (P : BitProtocol) (n h : ℕ) (graph : Graph h)
    (d : ℕ) (i : Fin (logSquaredRounds n)) : Instrument Bool d :=
  ((A.round V P n h graph d i).replies graph).samplerInstrument graph

/-- A physical implementation of the prepared matched branch. The rewind and
the repeated channel scores follow from its gates. -/
structure FaithfulDilation where
  round : A.Verifier → (P : BitProtocol) → (n h : ℕ) → Graph h → (d : ℕ) →
    Fin (logSquaredRounds n) → RewindCircuit.Circuit d
  matched : ∀ V P n h graph d i r (ρ : JointOperator d r),
    (round V P n h graph d i).matchedOutput (jointToOperator ρ) =
      jointToOperator ((A.matchedInstrument V P n h graph d i).branch true ρ)

/-- A circuit using the canonical record space is faithful whenever its
initialized forward action is the recorded Kraus isometry. -/
def FaithfulDilation.ofInitialized
    (U : ∀ (V : A.Verifier) (P : BitProtocol) (n h : ℕ) (graph : Graph h) (d : ℕ)
      (i : Fin (logSquaredRounds n)), Matrix.unitaryGroup
        (Fin (d * InstrumentDilation.workspace (A.matchedInstrument V P n h graph d i))) ℂ)
    (prepared : ∀ V P n h graph d i,
      let I := A.matchedInstrument V P n h graph d i
      (U V P n h graph d i).val * InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I) =
        InstrumentDilation.embed I) : A.FaithfulDilation where
  round V P n h graph d i :=
    InstrumentDilation.ofUnitary (A.matchedInstrument V P n h graph d i) (U V P n h graph d i)
  matched V P n h graph d i _ ρ :=
    InstrumentDilation.ofUnitary_matchedOutput (A.matchedInstrument V P n h graph d i)
      (U V P n h graph d i) (prepared V P n h graph d i) ρ

def canonicalDilation : A.FaithfulDilation where
  round V P n h graph d i := InstrumentDilation.circuit (A.matchedInstrument V P n h graph d i)
  matched V P n h graph d i _ ρ :=
    InstrumentDilation.circuit_matchedOutput (A.matchedInstrument V P n h graph d i) ρ

def programsWith (D : A.FaithfulDilation) : Programs where
  Verifier := A.Verifier
  Simulator := A.Verifier
  compile := id
  realRound := A.exactRealRound
  rewindRound := D.round

def programs : Programs := A.programsWith A.canonicalDilation

/-- Prove security for the supplied private gates by identifying only the
measured forward branch with the transcript instrument. -/
def implementationWith (D : A.FaithfulDilation) (P : BitProtocol) : Implementation P where
  programs := A.programsWith D
  realize V n X i := by
    change A.Verifier at V
    let d := X.privateDim
    let r := X.referenceDim
    let R := (A.round V P n X.vertices X.graph d i).replies X.graph
    let R' := R.atReference r
    let order := CycleOrdering.chooseOrder X.vertices X.witness
    have hw : orderedCycle order = X.witness :=
      CycleOrdering.chooseOrder_eq X.vertices X.witness X.validCycle
    refine {
      order := order
      witness_eq := hw
      pre := _
      replies := R'
      real_eq := ?_
      matched_eq := ?_ }
    · intro ρ
      change jointToOperator ((A.exactRealRound V P n X.vertices X.graph X.witness d i).branch () ρ.matrix) =
        R'.realOutput X.graph order ρ
      unfold exactRealRound
      rw [dite_eq_left ⟨X.validCycle, X.containsCycle⟩]
      exact R.honestInstrument_real X.graph X.witness ⟨_, hw⟩ X.containsCycle _ hw ρ
    · intro ρ
      change (D.round V P n X.vertices X.graph d i).matchedOutput
        (jointToOperator ρ.matrix) = R'.matchedOutput X.graph ρ
      calc
        _ = jointToOperator ((R.samplerInstrument X.graph).branch true ρ.matrix) :=
          D.matched V P n X.vertices X.graph d i r ρ.matrix
        _ = _ := by
          simpa only [R', Replies.samplerInstrument_reference] using R'.samplerInstrument_matched X.graph ρ

/-- Construct the finite denotation using the dense unitary completion. -/
def implementation (P : BitProtocol) : Implementation P :=
  A.implementationWith A.canonicalDilation P

end NativePrograms

end
end OwfCommit.VerifiedSimulation
