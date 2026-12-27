import OwfCommit.Simulation.MatrixSessionHybrid
import OwfCommit.Arguments.Graph.HamiltonianProtocol
import OwfCommit.Arguments.Permutations.PermutationSampling
import OwfCommit.Arguments.Soundness.SequentialSoundness
import OwfCommit.Simulation.SimulationBounds

/-! The matched challenge-one experiment commits either to the relabeled
graph or to the disclosed cycle. Its adaptive continuation may use that
cycle and its exact retained tapes. The simulator can draw the same cycle
law without reading the witness. -/

namespace OwfCommit.MatrixGuess

open HamiltonianProtocol hiding Cycle
open MatrixSessionHybrid PermutationSampling SimulationBounds
open scoped ENNReal

noncomputable section

abbrev entries (h : ℕ) := (edgeOrder h).length

abbrev TapeVector (P : BitProtocol) (n h : ℕ) := Edge h → Bits (P.senderCoins n)

abbrev CycleTapes (P : BitProtocol) (n : ℕ) {h : ℕ} (C : HamiltonianProtocol.Cycle h) :=
  ↥C → Bits (P.senderCoins n)

private def edgeAt {h : ℕ} (i : Fin (entries h)) : Edge h := (edgeOrder h).get i

private def matrixBits {h : ℕ} (G : Graph h) : Fin (entries h) → Bool := G ∘ edgeAt

private def cycleMatrix {h : ℕ} (C : HamiltonianProtocol.Cycle h) : Graph h := fun e => decide (e ∈ C)

private def restrictTapes {P n h} (C : HamiltonianProtocol.Cycle h) (tapes : TapeVector P n h) : CycleTapes P n C :=
  fun e => tapes e.val

/-- Recover the honest cycle-opening string for each retained edge in the
actual public commitment transcript. -/
def cycleAnswer {h : ℕ} (P : BitProtocol) (n : ℕ) (C : HamiltonianProtocol.Cycle h) (tapes : CycleTapes P n C)
    (t : Commitments h) : CycleResponse h where
  cycle := C
  witness e := P.openBit n true (tapes e) (t e.val)

def fullAnswer {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h) (π : Relabeling h)
    (tapes : TapeVector P n h) (t : Commitments h) : FullResponse h where
  π := π
  witness e := P.openBit n (relabelGraph π G e) (tapes e) (t e)

/-- The adaptive strategy and final test are parameterized by exactly the
disclosed edge set and its retained tapes. For a full response this set can
be the whole matrix. -/
structure Engine (P : BitProtocol) (n h d r : ℕ) where
  History : Type
  start : (C : HamiltonianProtocol.Cycle h) → CycleTapes P n C → History
  step : (C : HamiltonianProtocol.Cycle h) → CycleTapes P n C → Fin (entries h) → History → Step d
  advance : (C : HamiltonianProtocol.Cycle h) → (tapes : CycleTapes P n C) → (i : Fin (entries h)) → (hist : History) →
    ClassicalInteraction.PublicTrace (↥(step C tapes i hist).messages) (P.rounds n) → History
  test : (C : HamiltonianProtocol.Cycle h) → CycleTapes P n C → History → Density d r → ℝ
  range : ∀ C tapes hist ρ, test C tapes hist ρ ∈ Set.Icc (0 : ℝ) 1

namespace Engine

variable {P n h d r} (E : Engine P n h d r)

def plan (C : HamiltonianProtocol.Cycle h) (tapes : CycleTapes P n C) : Plan P n (entries h) d r E.History where
  step := E.step C tapes
  advance := E.advance C tapes
  retained i := if he : edgeAt i ∈ C then some (tapes ⟨edgeAt i, he⟩) else none
  test := E.test C tapes
  test_range := E.range C tapes

theorem retain_mem (C : HamiltonianProtocol.Cycle h) (tapes : CycleTapes P n C) (i : Fin (entries h))
    (s : Bits (P.senderCoins n)) (hs : (E.plan C tapes).retained i = some s) : edgeAt i ∈ C := by
  by_contra hi
  simp [plan, hi] at hs

def evaluate (C : HamiltonianProtocol.Cycle h) (tapes : CycleTapes P n C) (G : Graph h) (ρ : Density d r) : ℝ :=
  (E.plan C tapes).run (matrixBits G) (List.finRange (entries h)) (E.start C tapes) ρ

theorem evaluate_range (C : HamiltonianProtocol.Cycle h) (tapes : CycleTapes P n C) (G : Graph h) (ρ : Density d r) :
    E.evaluate C tapes G ρ ∈ Set.Icc (0 : ℝ) 1 := (E.plan C tapes).run_range _ _ _ _

end Engine

private theorem sum_pmf_real {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have hsum : (∑ a, p a) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional α), p.tsum_coe]
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hsum, ENNReal.toReal_one]

private theorem expectation_range {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : expectation p f ∈ Set.Icc (0 : ℝ) 1 := by
  unfold expectation
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a).1
  · calc
      _ ≤ ∑ a, (p a).toReal := Finset.sum_le_sum fun a _ =>
        mul_le_of_le_one_right ENNReal.toReal_nonneg (h a).2
      _ = _ := sum_pmf_real _

private theorem expectation_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (score : β → ℝ) : expectation (p.map f) score = expectation p (score ∘ f) := by
  classical
  have hm (b : β) : ((p.map f) b).toReal = ∑ a, if b = f a then (p a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ => by split <;> simp_all
    · intro a _
      split
      · exact p.apply_ne_top a
      · simp
  simp only [expectation, hm, Function.comp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne
    simp [hne]
  · simp

private def fairExpectation (zero one : ℝ) : ℝ :=
  expectation (PMF.uniformOfFintype Bool) (fun b => if b then one else zero)

private theorem twice_fairExpectation (zero one : ℝ) :
    2 * fairExpectation zero one = zero + one := by
  unfold fairExpectation expectation
  rw [Fintype.sum_bool]
  norm_num [PMF.uniformOfFintype_apply]
  ring

/-- The challenge-specific continuations operate on the same arbitrary
initial density, independent of the honest permutation and tapes. The
challenge-one continuation can see the cycle but cannot see its generating
permutation. -/
structure Game (P : BitProtocol) (n h d r : ℕ) where
  graph : Graph h
  order : Relabeling h
  witness : Contains graph (orderedCycle order)
  initial : Density d r
  zero : Relabeling h → Engine P n h d r
  one : Engine P n h d r

namespace Game

variable {P n h d r} (G : Game P n h d r)

private def honestCycle (π : Relabeling h) : HamiltonianProtocol.Cycle h := relabelCycle π (orderedCycle G.order)

private def cycleTrial (π : Relabeling h) (t : TapeVector P n h) : Experiment P n (entries h) where
  privateDim := d
  referenceDim := r
  History := G.one.History
  plan := G.one.plan (G.honestCycle π) (restrictTapes (G.honestCycle π) t)
  real := matrixBits (relabelGraph π G.graph)
  simulated := matrixBits (cycleMatrix (G.honestCycle π))
  agree i s hs := by
    have he := G.one.retain_mem _ _ i s hs
    have hw : Contains (relabelGraph π G.graph) (G.honestCycle π) :=
      (contains_relabel_iff π G.graph (orderedCycle G.order)).mpr G.witness
    simpa [matrixBits, cycleMatrix, he] using hw (edgeAt i) he
  history := G.one.start (G.honestCycle π) (restrictTapes (G.honestCycle π) t)
  initial := G.initial

private def ensemble : Ensemble P n (entries h) (Relabeling h × TapeVector P n h) where
  experiment x := G.cycleTrial x.1 x.2
  weight x := ((PMF.uniformOfFintype (Relabeling h)) x.1).toReal *
    ((PMF.uniformOfFintype (TapeVector P n h)) x.2).toReal
  nonneg _ := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_pmf_real (PMF.uniformOfFintype (TapeVector P n h)), mul_one]
    exact sum_pmf_real (PMF.uniformOfFintype (Relabeling h))

def zeroScore (π : Relabeling h) : ℝ :=
  expectation (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    (G.zero π).evaluate Finset.univ (restrictTapes Finset.univ t) (relabelGraph π G.graph) G.initial

theorem zeroScore_range (π : Relabeling h) : G.zeroScore π ∈ Set.Icc (0 : ℝ) 1 :=
  expectation_range _ _ fun _ => (G.zero π).evaluate_range _ _ _ _

def cycleScore (C : HamiltonianProtocol.Cycle h) : ℝ :=
  expectation (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    G.one.evaluate C (restrictTapes C t) (cycleMatrix C) G.initial

theorem cycleScore_range (C : HamiltonianProtocol.Cycle h) : G.cycleScore C ∈ Set.Icc (0 : ℝ) 1 :=
  expectation_range _ _ fun _ => G.one.evaluate_range _ _ _ _

def zeroExact : ℝ := expectation (PMF.uniformOfFintype (Relabeling h)) G.zeroScore

def honestOne : ℝ := G.ensemble.value 0

def honestOneScore (π : Relabeling h) : ℝ :=
  expectation (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    G.one.evaluate (G.honestCycle π) (restrictTapes (G.honestCycle π) t)
      (relabelGraph π G.graph) G.initial

theorem honestOne_eq_expectation : G.honestOne =
    expectation (PMF.uniformOfFintype (Relabeling h)) G.honestOneScore := by
  simp only [honestOne, Ensemble.value, ensemble, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => by congr 1

def cycleExact : ℝ := expectation (PMF.uniformOfFintype (Relabeling h))
  (fun π => G.cycleScore (orderedCycle π))

private theorem ensemble_last : G.ensemble.value (entries h) = G.cycleExact := by
  let p := PMF.uniformOfFintype (Relabeling h)
  have he : G.ensemble.value (entries h) = expectation p (fun π => G.cycleScore (G.honestCycle π)) := by
    simp only [Ensemble.value, ensemble, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => by
      congr 1
      exact Finset.sum_congr rfl fun t _ => by
        simp only [Experiment.value, hybrid_last, cycleTrial, Engine.evaluate]
  rw [he, cycleExact]
  change expectation p (G.cycleScore ∘ G.honestCycle) = expectation p (G.cycleScore ∘ orderedCycle)
  rw [← expectation_map, ← expectation_map]
  exact congrArg (fun law => expectation law G.cycleScore) (orderedWitness_uniformCoupling G.order)

/-- At uniform permutations the exact cycle endpoint has the same law as
the witness-free sampler before bounded sampling is introduced. -/
def matrixHybrids : MatchedSimulation.MatrixHybrids P n (entries h) G.honestOne G.cycleExact where
  value := G.ensemble.value
  first := rfl
  last := G.ensemble_last
  switch := G.ensemble.matrixHybrids.switch

def real : ℝ := G.zeroExact + G.honestOne

/-- For the test that only checks a match, the two honest scores test
complementary valid challenge labels. This gives its reference value. -/
theorem real_eq_one_of_complementary
    (hc : ∀ π, G.zeroScore π + G.honestOneScore π = 1) : G.real = 1 := by
  rw [real, G.honestOne_eq_expectation, zeroExact]
  unfold expectation
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, hc, mul_one]
  exact sum_pmf_real _

def sampledZero {N : ℕ} (decode : Fin N ≃ Relabeling h) (fallback : Relabeling h) : ℝ :=
  expectation (samplePermutation decode fallback n) G.zeroScore

def sampledCycle {N : ℕ} (decode : Fin N ≃ Relabeling h) (fallback : Relabeling h) : ℝ :=
  expectation (samplePermutation decode fallback n) (fun π => G.cycleScore (orderedCycle π))

def matched {N : ℕ} (decode : Fin N ≃ Relabeling h) (fallback : Relabeling h) : ℝ :=
  fairExpectation (G.sampledZero decode fallback) (G.sampledCycle decode fallback)

theorem twice_matched {N : ℕ} (decode : Fin N ≃ Relabeling h) (fallback : Relabeling h) :
    2 * G.matched decode fallback = G.sampledZero decode fallback + G.sampledCycle decode fallback :=
  twice_fairExpectation _ _

end Game

def samplerError (n : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ n

theorem samplerError_nonneg (n : ℕ) : 0 ≤ samplerError n := by unfold samplerError; positivity

theorem samplerError_negligible : Negligible (fun n => ENNReal.ofReal (samplerError n)) := by
  have h := SequentialSoundness.half_pow_negligible_linear (rounds := id)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  refine (h.add h).congr fun n => ?_
  change ENNReal.ofReal ((1 / 2 : ℝ) ^ n) + ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), samplerError, two_mul]

/-- In the actual fair mixture use `n` rejection attempts per permutation.
The two branches together cost at most twice the one-sampler exhaustion
probability. The bit switches are certified by actual commitment sessions. -/
def Game.toGuess {P n h d r} (G : Game P n h d r) {N : ℕ} [NeZero N]
    (decode : Fin N ≃ Relabeling h) (fallback : Relabeling h) :
    Guess P n (entries h) (2 * G.matched decode fallback) G.real (samplerError n) where
  zeroBranch := G.zeroExact
  honestCycle := G.honestOne
  simulatedCycle := G.cycleExact
  reference := rfl
  sampling := by
    have hz := abs_expectation_permutation_sub_uniform_le decode fallback n G.zeroScore G.zeroScore_range
    have hc := abs_expectation_permutation_sub_uniform_le decode fallback n
      (fun π => G.cycleScore (orderedCycle π)) (fun π => G.cycleScore_range (orderedCycle π))
    change |G.sampledZero decode fallback - G.zeroExact| ≤ (1 / 2 : ℝ) ^ n at hz
    change |G.sampledCycle decode fallback - G.cycleExact| ≤ (1 / 2 : ℝ) ^ n at hc
    rw [G.twice_matched]
    have he : G.sampledZero decode fallback + G.sampledCycle decode fallback -
        (G.zeroExact + G.cycleExact) = (G.sampledZero decode fallback - G.zeroExact) +
          (G.sampledCycle decode fallback - G.cycleExact) := by ring
    rw [he, samplerError]
    exact (abs_add_le _ _).trans (by linarith only [hz, hc])
  hybrids := G.matrixHybrids

theorem Game.match_error {P n h d r} (G : Game P n h d r) {N : ℕ} [NeZero N]
    (decode : Fin N ≃ Relabeling h) (fallback : Relabeling h)
    (hc : ∀ π, G.zeroScore π + G.honestOneScore π = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hide : ∀ R, (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal ε) :
    |G.matched decode fallback - 1 / 2| ≤ (entries h * ε + samplerError n) / 2 := by
  have hb := (G.toGuess decode fallback).bound hε hide
  rw [G.real_eq_one_of_complementary hc] at hb
  rw [show 2 * G.matched decode fallback - 1 = 2 * (G.matched decode fallback - 1 / 2) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  linarith only [hb]

end

end OwfCommit.MatrixGuess
