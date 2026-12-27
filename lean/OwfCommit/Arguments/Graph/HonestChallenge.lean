import OwfCommit.Simulation.MatrixGuess
import OwfCommit.Model.ProtocolCost

/-!
# Complementary challenge probabilities on an honest graph

For a fixed relabeled graph, retaining all sender tapes or just the cycle tapes gives the
same view before disclosure after averaging over the tapes. Assigning challenge zero to
aborts and missing challenges makes the two scores sum to one.
-/
namespace OwfCommit.HonestChallenge

open ClassicalInteraction MatrixSessionHybrid PermutationSampling
open HamiltonianProtocol MatrixGuess
open scoped ENNReal ComplexOrder

noncomputable section

private def mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) : ℝ :=
  expectation (PMF.uniformOfFintype α) f

private theorem mean_eq {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    mean f = (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := by
  simp only [mean, expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.mul_sum]

private theorem mean_const (α : Type) [Fintype α] [Nonempty α] (x : ℝ) :
    mean (fun _ : α => x) = x := by
  rw [mean_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero

private theorem mean_sum {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (f : α → β → ℝ) :
    mean (fun a => ∑ i, f a i) = ∑ i, mean (fun a => f a i) := by
  simp only [mean, expectation, Finset.mul_sum]
  exact Finset.sum_comm

private theorem mean_const_mul {α : Type} [Fintype α] [Nonempty α] (x : ℝ) (f : α → ℝ) :
    mean (fun a => x * f a) = x * mean f := by
  simp only [mean_eq, ← Finset.mul_sum, mul_left_comm]

private theorem mean_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (f : β → ℝ) : mean (fun a => f (e a)) = mean f := by
  rw [mean_eq, mean_eq, Fintype.card_congr e, e.sum_comp]

private theorem mean_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) : mean (fun p : α × β => f p.1 * g p.2) = mean f * mean g := by
  simp only [mean_eq, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- A score that depends on the other coordinates is independent of the tape at `i`. -/
private theorem mean_coordinate {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [Nonempty τ]
    (i : α) (f : τ → ℝ) (g : (α → τ) → ℝ)
    (independent : ∀ t s, (∀ j, j ≠ i → t j = s j) → g t = g s) :
    mean (fun t => f (t i) * g t) = mean f * mean g := by
  let e := Equiv.funSplitAt i τ
  let a : τ := Classical.choice inferInstance
  let tail (z : {j // j ≠ i} → τ) := g (e.symm (a, z))
  have first (p : τ × ({j // j ≠ i} → τ)) : e.symm p i = p.1 := by
    simp [e, Equiv.funSplitAt_symm_apply]
  have rest (p : τ × ({j // j ≠ i} → τ)) : g (e.symm p) = tail p.2 := by
    apply independent
    intro j hj
    simp [e, Equiv.funSplitAt_symm_apply, hj]
  have htail : mean g = mean tail := by
    rw [← mean_equiv e.symm g]
    simp_rw [rest]
    simpa only [one_mul, mean_const] using (mean_prod (fun _ : τ => (1 : ℝ)) tail)
  rw [← mean_equiv e.symm (fun t => f (t i) * g t), htail]
  simp_rw [first, rest]
  exact mean_prod f tail

private theorem mean_terminalMass (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) (b : Bool)
    (u : Label P n R) : mean (fun s => terminalMass P n R b (some s) u) =
      terminalMass P n R b none u := by
  rw [mean_eq]
  change (Fintype.card (Bits (P.senderCoins n)) : ℝ)⁻¹ *
    (∑ s, (tapeBlock P R n b s u).trace.re) = (block P R n b u).trace.re
  rw [block, Matrix.trace_smul, Matrix.trace_sum, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]

/-- One verifier logic up to the challenge. The measurements are determined by public
    session labels and the accumulated history. A missing challenge and an aborted
    session are both assigned the canonical challenge zero. -/
structure Strategy (P : BitProtocol) (n h d r : ℕ) where
  History : Type
  start : History
  step : Fin (entries h) → History → Step d
  advance : (i : Fin (entries h)) → (history : History) →
    PublicTrace (↥(step i history).messages) (P.rounds n) → History
  challenge : History → Instrument (Option Bool) d

namespace Strategy

variable {P : BitProtocol} {n h d r : ℕ} (E : Strategy P n h d r)

abbrev Context := E.History × Bool

/-- Probability of a canonical challenge label in the terminal joint state. -/
def score (b : Bool) (history : E.Context) (ρ : Density d r) : ℝ :=
  if history.2 then (if b then 0 else 1)
  else
    let I := E.challenge history.1
    let mass (c : Option Bool) := (I.branch c ρ.matrix).trace.re
    if b then mass (some true) else mass none + mass (some false)

private theorem score_total (history : E.Context) (ρ : Density d r) :
    E.score false history ρ + E.score true history ρ = 1 := by
  have hsum := (E.challenge history.1).sum_branch_trace ρ.matrix
  rw [Fintype.sum_option, Fintype.sum_bool, ρ.normalized] at hsum
  have hmass := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.one_re] at hmass
  cases habort : history.2 <;> simp [score, habort]
  linarith only [hmass]

private theorem score_nonneg (b : Bool) (history : E.Context) (ρ : Density d r) :
    0 ≤ E.score b history ρ := by
  have hm (c : Option Bool) : 0 ≤ ((E.challenge history.1).branch c ρ.matrix).trace.re :=
    (Complex.nonneg_iff.mp ((E.challenge history.1).branch_pos c ρ.positive).trace_nonneg).1
  cases habort : history.2 <;> cases b <;> simp [score, habort, hm, add_nonneg]

private theorem score_range (b : Bool) (history : E.Context) (ρ : Density d r) :
    E.score b history ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨E.score_nonneg _ _ _, ?_⟩
  cases b <;> linarith only [E.score_total history ρ, E.score_nonneg false history ρ,
    E.score_nonneg true history ρ]

private def update (i : Fin (entries h)) (history : E.Context)
    (trace : PublicTrace (↥(E.step i history.1).messages) (P.rounds n)) : E.Context :=
  (E.advance i history.1 trace, history.2 || MatrixSessionHybrid.PublicTrace.aborted trace)

private abbrev Tape (P : BitProtocol) (n : ℕ) := Bits (P.senderCoins n)

private abbrev TerminalTest :=
  { f : E.Context → Density d r → ℝ // ∀ history ρ, f history ρ ∈ Set.Icc 0 1 }

private def plan (test : E.TerminalTest) (retained : Fin (entries h) → Option (Tape P n)) :
    Plan P n (entries h) d r E.Context where
  step i history := E.step i history.1
  advance := E.update
  retained := retained
  test := test.val
  test_range := test.property

private abbrev matchPlan (b : Bool) := E.plan ⟨E.score b, E.score_range b⟩

/-- Continue the common pre-challenge verifier with a test of the terminal history and
    state after supplying the disclosure and its retained tape. -/
def withTest (test : (C : HamiltonianProtocol.Cycle h) → CycleTapes P n C → E.Context → Density d r → ℝ)
    (range : ∀ C tapes history ρ, test C tapes history ρ ∈ Set.Icc (0 : ℝ) 1) :
    MatrixGuess.Engine P n h d r where
  History := E.Context
  start _ _ := (E.start, false)
  step _ _ i history := E.step i history.1
  advance _ _ := E.update
  test := test
  range := range

/-- The match-only engine has no access to the cycle or the sender tapes. The plan
    retains tapes only to substitute the chosen honest coins into the pre-challenge sessions. -/
def engine (b : Bool) : MatrixGuess.Engine P n h d r :=
  E.withTest (fun _ _ => E.score b) (fun _ _ => E.score_range b)

private def tapeAt (C : HamiltonianProtocol.Cycle h) (t : TapeVector P n h) (i : Fin (entries h)) :
    Option (Tape P n) :=
  let edge := (edgeOrder h).get i
  if edge ∈ C then some (t edge) else none

private theorem after_eq (test : E.TerminalTest) (retained : Fin (entries h) → Option (Tape P n))
    (bits : Fin (entries h) → Bool) (ls : List (Fin (entries h))) (i : Fin (entries h))
    (history : E.Context) (ρ : Density d r) (u : Label P n ((E.step i history.1).receiver ρ)) :
    (E.plan test retained).after bits ls i history ρ u =
      let next := E.update i history u.val
      let state := (E.matchPlan false (fun _ => none)).afterState i history ρ u
      if MatrixSessionHybrid.PublicTrace.aborted u.val then test.val next state
      else (E.plan test retained).run bits ls next state := rfl

private theorem run_retained_congr (test : E.TerminalTest) (bits : Fin (entries h) → Bool)
    (ls : List (Fin (entries h))) (left right : Fin (entries h) → Option (Tape P n))
    (eq : ∀ i ∈ ls, left i = right i) (history : E.Context) (ρ : Density d r) :
    (E.plan test left).run bits ls history ρ = (E.plan test right).run bits ls history ρ := by
  induction ls generalizing history ρ with
  | nil => rfl
  | cons i ls ih =>
    rw [Plan.run_cons, Plan.run_cons]
    have hi : (E.plan test left).retained i = (E.plan test right).retained i := eq i (by simp)
    rw [hi]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    let v : Label P n ((E.step i history.1).receiver ρ) := u
    change (E.plan test left).after bits ls i history ρ v = (E.plan test right).after bits ls i history ρ v
    simp only [E.after_eq]
    by_cases hstop : MatrixSessionHybrid.PublicTrace.aborted v.val = true
    · simp only [hstop, ite_true]
    · simp only [hstop, Bool.false_eq_true, ite_false]
      exact ih (fun j hj => eq j (List.mem_cons_of_mem _ hj)) _ _

private theorem average_run (C : HamiltonianProtocol.Cycle h) (test : E.TerminalTest)
    (bits : Fin (entries h) → Bool) (ls : List (Fin (entries h))) (distinct : ls.Nodup)
    (history : E.Context) (ρ : Density d r) :
    mean (fun t : TapeVector P n h => (E.plan test (tapeAt C t)).run bits ls history ρ) =
      (E.plan test (fun _ => none)).run bits ls history ρ := by
  induction ls generalizing history ρ with
  | nil => exact mean_const _ _
  | cons i ls ih =>
    obtain ⟨himem, hnd⟩ := List.nodup_cons.mp distinct
    let R := (E.step i history.1).receiver ρ
    let W (t : TapeVector P n h) (u : Label P n R) := terminalMass P n R (bits i) (tapeAt C t i) u
    let Q (t : TapeVector P n h) (u : Label P n R) := (E.plan test (tapeAt C t)).after bits ls i history ρ u
    have hsum (t : TapeVector P n h) : (E.plan test (tapeAt C t)).run bits (i :: ls) history ρ =
        ∑ u, W t u * Q t u := rfl
    simp_rw [hsum]
    rw [mean_sum, Plan.run_cons]
    refine Finset.sum_congr rfl fun u _ => ?_
    change mean (fun t => W t u * Q t u) =
      terminalMass P n R (bits i) none u * (E.plan test (fun _ => none)).after bits ls i history ρ u
    have htail : mean (fun t => Q t u) = (E.plan test (fun _ => none)).after bits ls i history ρ u := by
      simp only [Q, E.after_eq]
      by_cases hstop : MatrixSessionHybrid.PublicTrace.aborted u.val = true
      · simp only [hstop, ite_true]
        exact mean_const _ _
      · simp only [hstop, Bool.false_eq_true, ite_false]
        exact ih hnd _ _
    let e := (edgeOrder h).get i
    by_cases he : e ∈ C
    · let f (s : Tape P n) := terminalMass P n R (bits i) (some s) u
      have hW (t : TapeVector P n h) : W t u = f (t e) := by
        change terminalMass P n R (bits i) (if e ∈ C then some (t e) else none) u = f (t e)
        rw [ite_eq_left he]
      simp_rw [hW]
      rw [mean_coordinate e f (fun t => Q t u), mean_terminalMass, htail]
      intro t s ht
      simp only [Q, E.after_eq]
      by_cases hstop : MatrixSessionHybrid.PublicTrace.aborted u.val = true
      · simp only [hstop, ite_true]
      · simp only [hstop, Bool.false_eq_true, ite_false]
        apply E.run_retained_congr
        intro j hj
        have hji : (edgeOrder h).get j ≠ e := fun h =>
          himem (((ProtocolCost.edgeOrder_nodup _).get_inj_iff.mp h) ▸ hj)
        unfold tapeAt
        dsimp only
        rw [ht _ hji]
    · have hW (t : TapeVector P n h) : W t u = terminalMass P n R (bits i) none u := by
        change terminalMass P n R (bits i) (if e ∈ C then some (t e) else none) u = _
        rw [ite_eq_right he]
      simp_rw [hW]
      rw [mean_const_mul, htail]

private theorem run_total (retained : Fin (entries h) → Option (Tape P n)) (bits : Fin (entries h) → Bool)
    (ls : List (Fin (entries h))) (history : E.Context) (ρ : Density d r) :
    (E.matchPlan false retained).run bits ls history ρ + (E.matchPlan true retained).run bits ls history ρ = 1 := by
  induction ls generalizing history ρ with
  | nil => exact E.score_total _ _
  | cons i ls ih =>
    rw [Plan.run_cons, Plan.run_cons]
    let R := (E.step i history.1).receiver ρ
    let W := terminalMass P n R (bits i) (retained i)
    change (∑ u : Label P n R, W u * (E.matchPlan false retained).after bits ls i history ρ u) +
      (∑ u : Label P n R, W u * (E.matchPlan true retained).after bits ls i history ρ u) = 1
    rw [← Finset.sum_add_distrib]
    have h (u : Label P n R) : (E.matchPlan false retained).after bits ls i history ρ u +
        (E.matchPlan true retained).after bits ls i history ρ u = 1 := by
      simp only [E.after_eq]
      by_cases hstop : MatrixSessionHybrid.PublicTrace.aborted u.val = true
      · simp only [hstop, ite_true]
        exact E.score_total _ _
      · simp only [hstop, Bool.false_eq_true, ite_false]
        exact ih _ _
    simp_rw [← mul_add, h, mul_one]
    exact terminalMass_total ..

/-- The graph experiment using the same adaptive verifier for both match labels. -/
def game (graph : Graph h) (order : Relabeling h) (contains : Contains graph (orderedCycle order))
    (initial : Density d r) : MatrixGuess.Game P n h d r where
  graph := graph
  order := order
  witness := contains
  initial := initial
  zero _ := E.engine false
  one := E.engine true

/-- The common experiment scores the actual challenge against `b`, using fresh independent
    honest sender tapes for the commitments. -/
def freshScore (b : Bool) (graph : Graph h) (initial : Density d r) : ℝ :=
  (E.matchPlan b (fun _ => none)).run (fun i => graph ((edgeOrder h).get i))
    (List.finRange (entries h)) (E.start, false) initial

/-- Test the terminal pre-disclosure history and its joint state after averaging the retained
    honest sender tapes. The test can use the complete adaptive history and arbitrary reference. -/
def averagedTest (C : HamiltonianProtocol.Cycle h) (test : E.Context → Density d r → ℝ)
    (range : ∀ history ρ, test history ρ ∈ Set.Icc 0 1) (graph : Graph h) (initial : Density d r) : ℝ :=
  expectation (PMF.uniformOfFintype (TapeVector P n h)) fun t =>
    (E.withTest (fun _ _ => test) (fun _ _ => range)).evaluate C (fun e => t e.val) graph initial

/-- The averaged pre-disclosure views for any retained-edge sets agree on every bounded
    terminal test. In particular, retaining the whole matrix and retaining only the cycle
    yield identical scores on the same relabeled graph. -/
theorem averagedTest_eq (left right : HamiltonianProtocol.Cycle h) (test : E.Context → Density d r → ℝ)
    (range : ∀ history ρ, test history ρ ∈ Set.Icc 0 1) (graph : Graph h) (initial : Density d r) :
    E.averagedTest left test range graph initial = E.averagedTest right test range graph initial :=
  (E.average_run left ⟨test, range⟩ _ _ (List.nodup_finRange _) _ _).trans
    (E.average_run right ⟨test, range⟩ _ _ (List.nodup_finRange _) _ _).symm

theorem zeroScore_eq_fresh (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (initial : Density d r) (π : Relabeling h) :
    (E.game graph order contains initial).zeroScore π = E.freshScore false (relabelGraph π graph) initial :=
  E.average_run Finset.univ ⟨E.score false, E.score_range false⟩ _ _ (List.nodup_finRange _) _ _

theorem honestOneScore_eq_fresh (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (initial : Density d r) (π : Relabeling h) :
    (E.game graph order contains initial).honestOneScore π =
      E.freshScore true (relabelGraph π graph) initial :=
  E.average_run (relabelCycle π (orderedCycle order)) ⟨E.score true, E.score_range true⟩
    _ _ (List.nodup_finRange _) _ _

/-- For each relabeling, the two honest challenge outcomes exhaust the same
pre-disclosure verifier experiment. This identity holds before averaging over
permutations and therefore applies to a bounded sampler as well. -/
theorem honestScores_sum (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (initial : Density d r) (π : Relabeling h) :
    (E.game graph order contains initial).zeroScore π +
      (E.game graph order contains initial).honestOneScore π = 1 := by
  rw [E.zeroScore_eq_fresh, E.honestOneScore_eq_fresh]
  exact E.run_total _ _ _ _ _

/-- The full and cycle branches run the same honest pre-challenge game after averaging their
    sender tapes. Their matching events exhaust the two outcomes of its canonical challenge. -/
theorem real_eq_one (graph : Graph h) (order : Relabeling h)
    (contains : Contains graph (orderedCycle order)) (initial : Density d r) :
    (E.game graph order contains initial).real = 1 :=
  MatrixGuess.Game.real_eq_one_of_complementary _ (E.honestScores_sum graph order contains initial)

end Strategy
end
end OwfCommit.HonestChallenge
