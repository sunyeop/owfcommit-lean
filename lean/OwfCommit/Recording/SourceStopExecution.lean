import OwfCommit.Recording.SourceRecordCounting
import OwfCommit.Arguments.Graph.ProverInstruments
import OwfCommit.Quantum.InstrumentComposition
import Mathlib.Tactic.FieldSimp

/-!
# Stopped and forced executions of a source recorder

Track the state before each scheduled draw and the earlier positive records. The resulting
path probabilities relate missed sources at a stopping point to the pair experiment obtained
by forcing two positions to use the same source.
-/
namespace OwfCommit.SourceStopExecution

open SourceRecordCounting RecordingCoverage ClassicalInteraction Matrix
open scoped ENNReal ComplexOrder

noncomputable section

/-- The local sampler draws only the next classical outcome. The tape of
selected sources and the stopping time are private to the controller. -/
structure Kernel (State Outcome : Type) (padded : ℕ) where
  draw : State → Fin padded → PMF Outcome
  advance : State → Fin padded → Outcome → State
  positive : Fin padded → Outcome → Option ℕ

namespace Kernel

variable {State Outcome : Type} {padded : ℕ}
  (K : Kernel State Outcome padded)

abbrev Schedule (T : ℕ) := Fin T → Fin padded
abbrev Outcomes (T : ℕ) := Fin T → Outcome

/-- Interpret one virtual execution for a fixed source schedule. Future
entries are only used as the execution reaches their slots. -/
def run (start : State) : (T : ℕ) → Schedule (padded := padded) T → PMF (Outcomes (Outcome := Outcome) T)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, tape => (K.draw start (tape 0)).bind fun o =>
      (run (K.advance start (tape 0) o) n (Fin.tail tape)).map (Fin.cons o)

/-- Traverse only the slots preceding the private stop. -/
def checkpoint (start : State) : (T : ℕ) → Schedule (padded := padded) T → Fin T → PMF State
  | 0, _, j => j.elim0
  | n + 1, tape, j => Fin.cases (PMF.pure start)
      (fun k => (K.draw start (tape 0)).bind fun o =>
        checkpoint (K.advance start (tape 0) o) n (Fin.tail tape) k) j

def before (start : State) {T : ℕ} :
    Schedule (padded := padded) T → Outcomes (Outcome := Outcome) T → Fin T → State :=
  match T with
  | 0 => fun _ _ j => j.elim0
  | _n + 1 => fun tape out j => Fin.cases start
      (fun k => before (K.advance start (tape 0) (out 0)) (Fin.tail tape) (Fin.tail out) k) j

/-- The joint current state and local outcome are a marginal of the virtual
execution. Running the later slots can be dropped without conditioning. -/
theorem checkpoint_marginal (start : State) {T : ℕ} (tape : Schedule (padded := padded) T)
    (j : Fin T) :
    (K.run start T tape).map (fun out => (K.before start tape out j, out j)) =
      (K.checkpoint start T tape j).bind (fun s => (K.draw s (tape j)).map (s, ·)) := by
  induction T generalizing start with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [run, checkpoint, Fin.cases_zero, before, Fin.cons_zero, PMF.pure_bind,
        PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1
      funext o
      exact PMF.map_const _ _
    · simp only [run, checkpoint, Fin.cases_succ, before, Fin.cons_succ, Fin.tail_cons,
        PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind]
      congr 1
      funext o
      exact ih _ (Fin.tail tape) k

/-- In particular, setting the source at the stop does not affect the
state on which the terminal sample is taken. -/
theorem checkpoint_update (start : State) {T : ℕ} (tape : Schedule (padded := padded) T)
    (j : Fin T) (c : Fin padded) :
    K.checkpoint start T (Function.update tape j c) j = K.checkpoint start T tape j := by
  induction T generalizing start with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · simp only [checkpoint, Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      congr 1
      funext o
      have ht : Fin.tail (Function.update tape k.succ c) =
          Function.update (Fin.tail tape) k c := by
        funext i
        by_cases h : i = k
        · subst i
          simp [Fin.tail]
        · change Function.update tape k.succ c i.succ = Function.update (Fin.tail tape) k c i
          rw [Function.update_of_ne (Fin.succ_injective _ |>.ne h), Function.update_of_ne h]
          rfl
      rw [ht]
      exact ih _ (Fin.tail tape) k

def withFreshStop {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)] {Y : Type}
    (start : State) (estimateAndSample : State → PMF Y) : PMF (Fin T × Y) :=
  (PMF.uniformOfFintype (Fin T)).bind fun j =>
    (PMF.uniformOfFintype (Schedule (padded := padded) T)).bind fun tape =>
      (K.checkpoint start T tape j).bind fun s => (estimateAndSample s).map (j, ·)

end Kernel

section TapeCounting

variable {padded T sites : ℕ} {Outcome : Type} [Fintype Outcome]

abbrev Schedule := Fin T → Fin padded

/-- The recorded source is exactly the chosen live source. Dummy sources
and nonpositive outcomes have no record. -/
def trace (read : Fin padded → Outcome → Option ℕ) (tape : Schedule (T := T) (padded := padded))
    (out : Fin T → Outcome) : Trace sites T ℕ :=
  fun j => if h : (tape j).val < sites then
    (read (tape j) (out j)).map (fun z => (⟨(tape j).val,h⟩, z))
  else none

omit [Fintype Outcome] in
theorem pair_same_source (read : Fin padded → Outcome → Option ℕ)
    (tape : Schedule (T := T) (padded := padded)) (out : Fin T → Outcome) (i j : Fin T)
    (h : DistinctPair (trace (sites := sites) read tape out) i j) : tape i = tape j := by
  obtain ⟨_, hi, he, _⟩ := h
  have hj : source (trace (sites := sites) read tape out) j ≠ none := he ▸ hi
  have hvi : (tape i).val < sites := by
    by_contra hn
    exact hi (by simp [source, trace, hn])
  have hvj : (tape j).val < sites := by
    by_contra hn
    exact hj (by simp [source, trace, hn])
  cases ri : read (tape i) (out i) <;> cases rj : read (tape j) (out j) <;>
    simp [source, trace, hvi, hvj, ri, rj] at hi hj he
  exact Fin.ext he

def force (tape : Schedule (T := T) (padded := padded)) (i j : Fin T) (c : Fin padded) :
    Schedule (T := T) (padded := padded) :=
  Function.update (Function.update tape i c) j c

private abbrev Fixed (i j : Fin T) (c : Fin padded) :=
  {tape : Schedule (T := T) (padded := padded) // tape i = c ∧ tape j = c}

/-- Independent uniform selections at the two ordered slots can be split
off from the untouched tape. Forcing keeps exactly those remaining coins. -/
private def forceEquiv (i j : Fin T) (hne : i ≠ j) (c : Fin padded) :
    Schedule (T := T) (padded := padded) ≃ Fixed i j c × (Fin padded × Fin padded) where
  toFun t := ⟨⟨force t i j c, by simp [force, Function.update_of_ne hne]⟩, t i, t j⟩
  invFun x := Function.update (Function.update x.1.val i x.2.1) j x.2.2
  left_inv t := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [force, Function.update_of_ne hne]
    · by_cases hj : k = j
      · subst k
        simp
      · simp [force, Function.update_of_ne hi, Function.update_of_ne hj]
  right_inv x := by
    rcases x with ⟨⟨t, hti, htj⟩, a, b⟩
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases hi : k = i
      · subst k
        simp [force, Function.update_of_ne hne, hti]
      · by_cases hj : k = j
        · subst k
          simp [force, htj]
        · simp [force, Function.update_of_ne hi, Function.update_of_ne hj]
    · apply Prod.ext
      · simp [Function.update_of_ne hne]
      · simp

def eventProb {A : Type} [Fintype A] (μ : PMF A) (ok : A → Prop) : ℝ := by
  classical exact ∑ a, if ok a then (μ a).toReal else 0

private theorem eventProb_range {A : Type} [Fintype A] (μ : PMF A) (ok : A → Prop) :
    eventProb μ ok ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h : ∑ a, μ a = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional A), μ.tsum_coe]
  have hm : ∑ a, (μ a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), h, ENNReal.toReal_one]
  refine ⟨Finset.sum_nonneg fun a _ => ?_, ?_⟩
  · by_cases ha : ok a <;> simp [ha, ENNReal.toReal_nonneg]
  · rw [← hm]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : ok a <;> simp [ha, ENNReal.toReal_nonneg]

theorem eventProb_apply {A : Type} [Fintype A] (μ : PMF A) (f : A → Bool) :
    eventProb μ (fun x => f x = true) = (μ.map f true).toReal := by
  classical
  unfold eventProb
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun x _ => by
      cases h : f x <;> simp [h]
  · intro x _
    split
    · exact μ.apply_ne_top _
    · simp

private theorem uniform_average {A : Type} [Fintype A] [Nonempty A] (run : A → PMF Bool) :
    (((PMF.uniformOfFintype A).bind run) true).toReal =
      (∑ a, (run a true).toReal) / Fintype.card A := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  rw [div_eq_mul_inv, mul_comm]

namespace Kernel

variable {Memory : Type} (K : Kernel Memory Outcome padded)
  (start : Memory) (count_pos : 0 < padded)

private def rawPair (tape : Schedule (padded := padded) T) (ij : Fin T × Fin T) : ℝ :=
  eventProb (K.run start T tape) (fun out => DistinctPair (trace (sites := sites) K.positive tape out) ij.1 ij.2)

def pathWeight (x : Schedule (padded := padded) T × (Fin T → Outcome)) : ℝ :=
  (K.run start T x.1 x.2).toReal / Fintype.card (Schedule (padded := padded) T)

private theorem tape_card_pos (hp : 0 < padded) : 0 < Fintype.card (Schedule (padded := padded) T) := by
  let ⟨c⟩ : Nonempty (Fin padded) := Fin.pos_iff_nonempty.mp hp
  exact Fintype.card_pos_iff.mpr ⟨fun _ => c⟩

omit [Fintype Outcome] in
theorem pathWeight_nonneg (x : Schedule (padded := padded) T × (Fin T → Outcome)) :
    0 ≤ K.pathWeight start x := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

include count_pos in
theorem pathWeight_sum : (∑ x : Schedule (padded := padded) T × (Fin T → Outcome),
    K.pathWeight start x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pathWeight, ← Finset.sum_div]
  have h (tape : Schedule (padded := padded) T) :
      ∑ x, (K.run start T tape x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => (K.run start T tape).apply_ne_top x),
      ← tsum_fintype (L := SummationFilter.unconditional (Fin T → Outcome)),
      (K.run start T tape).tsum_coe, ENNReal.toReal_one]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (tape_card_pos (T := T) count_pos).ne')

/-- The pair experiment aborts before calling the local operations for a
dummy source or a slot pair in the wrong order. -/
def forcedProb (ij : Fin T × Fin T) (c : Fin padded) : ℝ := by
  classical
  exact if ij.1 < ij.2 ∧ c.val < sites then
    (∑ tape : Schedule (padded := padded) T, K.rawPair (sites := sites) start (force tape ij.1 ij.2 c) ij) /
      Fintype.card (Schedule (padded := padded) T)
  else 0

include count_pos in
theorem forcedProb_range (ij : Fin T × Fin T) (c : Fin padded) :
    K.forcedProb (sites := sites) start ij c ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold forcedProb
  split
  · constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => (eventProb_range _ _).1) (Nat.cast_nonneg _)
    · apply (div_le_one (Nat.cast_pos.mpr (tape_card_pos (T := T) count_pos))).mpr
      calc
        _ ≤ ∑ _t : Schedule (padded := padded) T, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => (eventProb_range _ _).2
        _ = _ := by simp
  · simp

private theorem rawPair_wrong_order (tape : Schedule (padded := padded) T)
    (ij : Fin T × Fin T) (hn : ¬ ij.1 < ij.2) :
    K.rawPair (sites := sites) start tape ij = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right fun h => hn h.1

private theorem rawPair_dummy (tape : Schedule (padded := padded) T)
    (ij : Fin T × Fin T) (hn : ¬ (tape ij.1).val < sites) :
    K.rawPair (sites := sites) start tape ij = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right fun h => h.2.1 (by simp [source, trace, hn])

private theorem rawPair_unequal (tape : Schedule (padded := padded) T)
    (ij : Fin T × Fin T) (hn : tape ij.1 ≠ tape ij.2) :
    K.rawPair (sites := sites) start tape ij = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  exact ite_eq_right fun h => hn (pair_same_source K.positive tape a ij.1 ij.2 h)

private theorem forcedProb_eq (ij : Fin T × Fin T) (c : Fin padded) :
    K.forcedProb (sites := sites) start ij c =
      (∑ tape : Schedule (padded := padded) T, K.rawPair (sites := sites) start (force tape ij.1 ij.2 c) ij) /
        Fintype.card (Schedule (padded := padded) T) := by
  classical
  by_cases h : ij.1 < ij.2 ∧ c.val < sites
  · simp [forcedProb, h]
  · rw [forcedProb, ite_eq_right h]
    suffices hs :
        (∑ tape : Schedule (padded := padded) T,
          K.rawPair (sites := sites) start (force tape ij.1 ij.2 c) ij) = 0 by simp [hs]
    apply Finset.sum_eq_zero
    intro tape _
    by_cases ho : ij.1 < ij.2
    · apply K.rawPair_dummy start
      simpa [force, Function.update_of_ne ho.ne] using (fun hc => h ⟨ho, hc⟩ :
        ¬ c.val < sites)
    · exact K.rawPair_wrong_order start _ _ ho

include count_pos in
/-- Exactly the selected coordinates are forced. Ordinary path weights
charge the two source choices separately, and both experiments keep
prefix failures and every other choice. -/
theorem ordinaryPairLaw (ij : Fin T × Fin T) :
    pairAt (K.pathWeight start)
      (fun x => trace (sites := sites) K.positive x.1 x.2) ij =
      (∑ c, K.forcedProb (sites := sites) start ij c) / (padded : ℝ)^2 := by
  classical
  change (∑ x : Schedule (padded := padded) T × (Fin T → Outcome),
      (if DistinctPair (trace (sites := sites) K.positive x.1 x.2) ij.1 ij.2 then
        K.pathWeight start x else 0)) = _
  rw [Fintype.sum_prod_type]
  have hmain :
      (∑ tape, ∑ out, if DistinctPair (trace (sites := sites) K.positive tape out) ij.1 ij.2 then
        K.pathWeight start (tape, out) else 0) =
        (∑ tape : Schedule (padded := padded) T, K.rawPair (sites := sites) start tape ij) /
          Fintype.card (Schedule (padded := padded) T) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro tape _
    rw [rawPair, eventProb, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro out _
    by_cases h : DistinctPair (trace (sites := sites) K.positive tape out) ij.1 ij.2 <;>
      simp [h, pathWeight]
  rw [hmain]
  by_cases h : ij.1 < ij.2
  · have part :
        (∑ tape : Schedule (padded := padded) T, K.rawPair (sites := sites) start tape ij) =
        ∑ c : Fin padded, ∑ t : Fixed ij.1 ij.2 c, K.rawPair (sites := sites) start t.val ij := by
      have subset (c : Fin padded) :
          (∑ t : Fixed ij.1 ij.2 c, K.rawPair (sites := sites) start t.val ij) =
          ∑ t : Schedule (padded := padded) T, if t ij.1 = c ∧ t ij.2 = c then
            K.rawPair (sites := sites) start t ij else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun t => t ij.1 = c ∧ t ij.2 = c))
          (by intro t; simp) (fun t => K.rawPair (sites := sites) start t ij), Finset.sum_filter]
      simp_rw [subset]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro tape _
      by_cases same : tape ij.1 = tape ij.2
      · rw [Finset.sum_eq_single_of_mem (tape ij.1) (Finset.mem_univ _)]
        · simp [same]
        · intro c _ hc
          simp [Ne.symm hc]
      · simp [K.rawPair_unequal start tape ij same]
    have push (c : Fin padded) :
        (∑ tape : Schedule (padded := padded) T,
          K.rawPair (sites := sites) start (force tape ij.1 ij.2 c) ij) =
          (padded : ℝ)^2 * ∑ t : Fixed ij.1 ij.2 c, K.rawPair (sites := sites) start t.val ij := by
      let e := forceEquiv ij.1 ij.2 h.ne c
      change (∑ t, K.rawPair (sites := sites) start (e t).1.val ij) = _
      rw [e.sum_comp (fun t => K.rawPair (sites := sites) start t.1.val ij), Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← pow_two, Nat.cast_pow]
      rw [Finset.mul_sum]
    simp_rw [K.forcedProb_eq start, push]
    rw [part, ← Finset.sum_div, ← Finset.mul_sum]
    have hp : (padded : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr count_pos.ne'
    field_simp
  · have hz (tape : Schedule (padded := padded) T) :=
      K.rawPair_wrong_order (sites := sites) start tape ij h
    simp [hz, forcedProb, h]

end Kernel

end TapeCounting

section Selection

variable {padded T sites : ℕ} {State Outcome : Type}

private def oneEquiv (j : Fin T) (c : Fin padded) :
    (Fin T → Fin padded) ≃ {t : Fin T → Fin padded // t j = c} × Fin padded where
  toFun t := ⟨⟨Function.update t j c, Function.update_self j c t⟩, t j⟩
  invFun x := Function.update x.1.val j x.2
  left_inv t := by
    funext k
    by_cases h : k = j
    · subst k; simp
    · simp [Function.update_of_ne h]
  right_inv x := by
    rcases x with ⟨⟨t,ht⟩,a⟩
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases h : k = j
      · subst k; simp [ht]
      · simp [Function.update_of_ne h]
    · simp

private theorem sum_tape_restricted (j : Fin T) (c : Fin padded) (g : (Fin T → Fin padded) → ℝ)
    (hg : ∀ t : Fin T → Fin padded, g (Function.update t j c) = g t) :
    ∑ t, g t = (padded : ℝ) * ∑ t : {t : Fin T → Fin padded // t j = c}, g t.val := by
  classical
  let e := oneEquiv j c
  have he := e.sum_comp (fun x => g x.1.val)
  calc
    _ = ∑ t, g (e t).1.val := Finset.sum_congr rfl fun t _ => (hg t).symm
    _ = _ := by
      rw [he, Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

namespace Kernel

variable (K : Kernel State Outcome padded) (start : State)

def checkpointTest (test : State → PMF Bool) (tape : Fin T → Fin padded) (j : Fin T) : ℝ :=
  ((K.checkpoint start T tape j).bind test true).toReal

def liveTest (event : State → Fin padded → Outcome → Bool) (tape : Fin T → Fin padded)
    (j : Fin T) : ℝ :=
  K.checkpointTest start (fun s => (K.draw s (tape j)).map (event s (tape j))) tape j

/-- Sum the full witness miss mass before choosing a source and include
all prefix failures in the checkpoint law. -/
def heavyMiss (miss : State → Fin sites → PMF Bool) (j : Fin T) : ℝ :=
  (∑ c, ∑ tape : Fin T → Fin padded, K.checkpointTest start (fun s => miss s c) tape j) /
    Fintype.card (Fin T → Fin padded)

/-- Local progress on the chosen live site pays exactly one uniform padded
source coordinate. The checkpoint cannot see or depend on that choice. -/
theorem heavyMiss_le_live (miss : State → Fin sites → PMF Bool)
    (event : State → Fin padded → Outcome → Bool) (pad : sites ≤ padded)
    (localBound : ∀ s (c : Fin sites), (miss s c) true ≤
      ((K.draw s (c.castLE pad)).map (event s (c.castLE pad))) true) (j : Fin T) :
    K.heavyMiss start miss j ≤ (padded : ℝ) *
      ((∑ tape : Fin T → Fin padded, K.liveTest start event tape j) / Fintype.card (Fin T → Fin padded)) := by
  classical
  unfold heavyMiss
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hfix (c : Fin sites) :
      (∑ tape : Fin T → Fin padded, K.checkpointTest start (fun s => miss s c) tape j) =
        (padded : ℝ) *
        ∑ tape : {t : Fin T → Fin padded // t j = c.castLE pad},
          K.checkpointTest start (fun s => miss s c) tape.val j :=
    sum_tape_restricted j (c.castLE pad) _ (fun t => by
      unfold checkpointTest
      rw [K.checkpoint_update])
  simp_rw [hfix]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ c : Fin sites, ∑ t : {t : Fin T → Fin padded // t j = c.castLE pad},
        K.liveTest start event t.val j := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro t _
      unfold liveTest checkpointTest
      apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      rw [PMF.bind_apply, PMF.bind_apply]
      apply ENNReal.tsum_le_tsum
      intro s
      simp only [t.property]
      gcongr
      exact localBound s c
    _ ≤ _ := by
      have hfilter (c : Fin sites) :
          (∑ t : {t : Fin T → Fin padded // t j = c.castLE pad},
            K.liveTest start event t.val j) =
          ∑ t : Fin T → Fin padded, if t j = c.castLE pad then K.liveTest start event t j else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun t => t j = c.castLE pad))
          (by intro x; simp) (fun x => K.liveTest start event x j), Finset.sum_filter]
      simp_rw [hfilter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro t _
      by_cases hp : ∃ c : Fin sites, t j = c.castLE pad
      · obtain ⟨c,hc⟩ := hp
        rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
        · simp [hc]
        · intro z _ hn
          apply ite_eq_right
          intro hz
          exact hn (Fin.ext (congrArg (Fin.val : Fin padded → ℕ) (hz.symm.trans hc)))
      · have hz (c : Fin sites) : t j ≠ c.castLE pad := fun h => hp ⟨c,h⟩
        simp [hz, liveTest, checkpointTest, ENNReal.toReal_nonneg]

end Kernel
end Selection

section Saved

variable {sites T : ℕ}

private def earlier (tr : Trace sites T ℕ) (j : Fin T) (c : Fin sites) : Finset (Fin T) := by
  classical exact Finset.univ.filter fun i => i < j ∧ source tr i = some c

private theorem mem_earlier (tr : Trace sites T ℕ) (j i : Fin T) (c : Fin sites) :
    i ∈ earlier tr j c ↔ i < j ∧ source tr i = some c := by
  classical simp [earlier]

/-- Only the first positive index for this live source is used by the
progress test. This list is computed from the records preceding the stop. -/
def saved (tr : Trace sites T ℕ) (j : Fin T) (c : Fin sites) : Option ℕ := by
  classical
  exact if h : (earlier tr j c).Nonempty then
    (tr ((earlier tr j c).min' h)).map Prod.snd
  else none

private theorem first_earlier (tr : Trace sites T ℕ) (j : Fin T) (c : Fin sites)
    (hn : (earlier tr j c).Nonempty) : First tr ((earlier tr j c).min' hn) := by
  let i := (earlier tr j c).min' hn
  have hi : i < j ∧ source tr i = some c := (mem_earlier tr j i c).mp (Finset.min'_mem _ _)
  refine ⟨?_, ?_⟩
  · change source tr i ≠ none
    simp [hi.2]
  intro k hk hm
  have hmem := (mem_earlier tr j k c).mpr ⟨hk.trans hi.1, hm.trans hi.2⟩
  exact (not_le_of_gt hk) (Finset.min'_le _ _ hmem)

private theorem first_unique (tr : Trace sites T ℕ) (i k : Fin T)
    (hi : First tr i) (hk : First tr k) (he : source tr i = source tr k) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact (hk.2 _ h he).elim
  · exact h
  · exact (hi.2 _ h he.symm).elim

theorem uncovered_iff_saved (tr : Trace sites T ℕ) (j : Fin T) (c : Fin sites) (z : ℕ)
    (hj : tr j = some (c, z)) :
    Uncovered tr j ↔ saved tr j c ≠ some z := by
  classical
  have hs : source tr j = some c := by simp [source, hj]
  by_cases h : (earlier tr j c).Nonempty
  · let i := (earlier tr j c).min' h
    have hi : i < j ∧ source tr i = some c := (mem_earlier tr j i c).mp (Finset.min'_mem _ _)
    have hf : First tr i := first_earlier tr j c h
    have he : source tr i = source tr j := hi.2.trans hs.symm
    have hn : ¬ First tr j := fun hfirst => hfirst.2 i hi.1 he
    change Uncovered tr j ↔ (if h : (earlier tr j c).Nonempty then
      (tr ((earlier tr j c).min' h)).map Prod.snd else none) ≠ _
    rw [dite_eq_left h]
    have heq : (tr i).map Prod.snd = some z ↔ tr i = tr j := by
      have hi' := hi.2
      unfold source at hi'
      cases rec : tr i with
      | none => simp [rec] at hi'
      | some x =>
        obtain ⟨u, v⟩ := x
        simp [rec] at hi'
        subst u
        simp [hj]
    constructor
    · rintro (hfirst | ⟨k, hk, hpair⟩)
      · exact (hn hfirst).elim
      · have hki := first_unique tr k i hk hf (hpair.2.2.1.trans he.symm)
        exact fun hval => hpair.2.2.2 (hki.symm ▸ heq.mp hval)
    · intro hval
      exact Or.inr ⟨i, hf, hi.1, hf.1, he, fun heq' => hval (heq.mpr heq')⟩
  · have hf : First tr j := by
      refine ⟨by simp [hs], fun i hi hval => h ?_⟩
      exact ⟨i, (mem_earlier tr j i c).mpr ⟨hi, hval.trans hs⟩⟩
    simp [saved, h, show Uncovered tr j from Or.inl hf]

private def indexFor (c : Fin sites) (rec : Option (Fin sites × ℕ)) : Option ℕ :=
  rec.bind fun p => if p.1 = c then some p.2 else none

private theorem indexFor_none (c : Fin sites) (x : Option (Fin sites × ℕ)) :
    indexFor c x = none ↔ x.map Prod.fst ≠ some c := by
  cases x with
  | none => simp [indexFor]
  | some p =>
    by_cases h : p.1 = c <;> simp [indexFor, h]

private theorem find_none (tr : Trace sites T ℕ) (j : Fin T) (c : Fin sites)
    (h : ∀ i < j, source tr i ≠ some c) :
    ((List.ofFn tr).take j.val).findSome? (indexFor c) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro v hv
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hv
  have hj : k < j.val := by
    rw [List.length_take, List.length_ofFn, min_eq_left j.isLt.le] at hk
    exact hk
  let i : Fin T := ⟨k,hj.trans j.isLt⟩
  have hv' : tr i = v := by
    rw [List.getElem_take, List.getElem_ofFn] at he
    exact he
  rw [← hv', indexFor_none]
  exact h i hj

/-- The saved singleton is found by scanning the actual earlier records
in chronological order. -/
theorem saved_eq_find (tr : Trace sites T ℕ) (j : Fin T) (c : Fin sites) :
    saved tr j c = ((List.ofFn tr).take j.val).findSome? (indexFor c) := by
  classical
  by_cases h : (earlier tr j c).Nonempty
  · let i := (earlier tr j c).min' h
    have hi := (mem_earlier tr j i c).mp (Finset.min'_mem _ h)
    have hf : First tr i := first_earlier tr j c h
    let xs := List.ofFn tr
    have hlen : i.val < xs.length := by simp [xs]
    have htake : xs.take j.val =
        xs.take i.val ++ (xs.drop i.val).take (j.val - i.val) := by
      conv_lhs => rw [← List.take_append_drop i.val xs]
      rw [List.take_append, List.length_take, min_eq_left hlen.le]
      rw [List.take_of_length_le (by
        rw [List.length_take, min_eq_left hlen.le]
        exact hi.1.le)]
    have htail : xs.drop i.val = tr i :: xs.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlen]
      simp [xs]
    have hsub : j.val - i.val = (j.val - i.val - 1) + 1 := by
      have he : i.val < j.val := hi.1
      omega
    have he := find_none tr i c (fun k hk hval => hf.2 k hk (hval.trans hi.2.symm))
    change saved tr j c = (xs.take j.val).findSome? _
    rw [htake, htail, hsub, List.take_succ_cons, List.findSome?_append, he]
    unfold saved
    rw [dite_eq_left h]
    change (tr i).map Prod.snd = (none : Option ℕ).or ((tr i :: _).findSome? _)
    have hv := hi.2
    unfold source at hv
    cases eq : tr i with
    | none => simp [eq] at hv
    | some p =>
      obtain ⟨u,v⟩ := p
      simp [eq] at hv
      subst u
      simp [indexFor]
  · rw [saved, dite_eq_right h]
    symm
    apply find_none
    exact fun i hi hp => h ⟨i,(mem_earlier tr j i c).mpr ⟨hi,hp⟩⟩

end Saved

namespace Kernel

variable {State Outcome : Type} {padded sites T : ℕ} (K : Kernel State Outcome padded)

abbrev Log := List (Fin padded × Outcome)

/-- Retain raw records, including their seeds and failures. Analysis of
positivity is not a physical operation of the recorder. -/
def logged : Kernel (State × Log (padded := padded) (Outcome := Outcome)) Outcome padded where
  draw p c := K.draw p.1 c
  advance p c o := (K.advance p.1 c o, p.2 ++ [(c,o)])
  positive := K.positive

theorem logged_before (start : State × Log (padded := padded) (Outcome := Outcome))
    (tape : Schedule (padded := padded) T) (out : Fin T → Outcome) (j : Fin T) :
    (K.logged.before start tape out j).2 = start.2 ++
      (List.ofFn fun k => (tape k, out k)).take j.val := by
  induction T generalizing start with
  | zero => exact j.elim0
  | succ T ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [before]
    · change (K.logged.before (K.logged.advance start (tape 0) (out 0))
        (Fin.tail tape) (Fin.tail out) k).2 = _
      rw [ih]
      simp [logged, List.ofFn_succ, List.append_assoc, Fin.tail]

private def entry (x : Fin padded × Outcome) : Option (Fin sites × ℕ) :=
  trace (sites := sites) K.positive (fun _ : Fin 1 => x.1) (fun _ => x.2) 0

def savedLog (log : Log (padded := padded) (Outcome := Outcome)) (c : Fin sites) : Option ℕ :=
  log.findSome? (fun x => indexFor c (K.entry x))

/-- Decoding a saved classical log depends only on the positive-record test. -/
theorem savedLog_congr {Other : Type} (L : Kernel Other Outcome padded)
    (h : K.positive = L.positive) (log : Log (padded := padded) (Outcome := Outcome))
    (c : Fin sites) : K.savedLog log c = L.savedLog log c := by
  cases K
  cases L
  cases h
  rfl

theorem savedLog_none (zero : ∀ c o, K.positive c o = none)
    (log : Log (padded := padded) (Outcome := Outcome)) (c : Fin sites) :
    K.savedLog log c = none := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    have empty : K.entry (sites := sites) x = none := by simp [entry,trace,zero]
    simpa only [savedLog,List.findSome?_cons,empty,indexFor,Option.bind_none,Option.none_or] using ih

theorem savedLog_before (s : State) (tape : Schedule (padded := padded) T) (out : Fin T → Outcome)
    (j : Fin T) (c : Fin sites) :
    K.savedLog (K.logged.before (s,[]) tape out j).2 c =
      saved (trace (sites := sites) K.positive tape out) j c := by
  rw [K.logged_before, List.nil_append, saved_eq_find]
  unfold savedLog
  change ((List.ofFn fun k => (tape k,out k)).take j.val).findSome? (indexFor c ∘ K.entry) = _
  rw [← List.findSome?_map, List.map_take, List.map_ofFn]
  rfl

def progressEvent (p : State × Log (padded := padded) (Outcome := Outcome))
    (c : Fin padded) (o : Outcome) : Bool := by
  classical
  exact match K.entry (sites := sites) (c,o) with
    | none => false
    | some (site, z) => decide (K.savedLog p.2 site ≠ some z)

/-- The later-slot event in the actual log is exactly the counting
predicate, even if some prior cycles failed or repeated the same index. -/
theorem progress_before (s : State) (tape : Schedule (padded := padded) T) (out : Fin T → Outcome)
    (j : Fin T) :
    K.progressEvent (sites := sites) (K.logged.before (s,[]) tape out j) (tape j) (out j) = true ↔
      Uncovered (trace (sites := sites) K.positive tape out) j := by
  classical
  let tr := trace (sites := sites) K.positive tape out
  have he : K.entry (sites := sites) (tape j,out j) = tr j := rfl
  cases h : tr j with
  | none =>
    have hs : source tr j = none := by simp [source,h]
    have hu : ¬ Uncovered tr j := by
      rintro (hfirst | ⟨i, _, hi⟩)
      · exact hfirst.1 hs
      · exact hi.2.1 (hi.2.2.1.trans hs)
    change K.progressEvent (sites := sites) _ _ _ = true ↔ Uncovered tr j
    unfold progressEvent
    rw [he,h]
    simp [hu]
  | some p =>
    obtain ⟨c,z⟩ := p
    change K.progressEvent (sites := sites) _ _ _ = true ↔ Uncovered tr j
    unfold progressEvent
    rw [he,h]
    simp only [decide_eq_true_eq, K.savedLog_before]
    exact (uncovered_iff_saved tr j c z h).symm

theorem progress_realizes_atSlot [Fintype Outcome] (s : State) (j : Fin T) :
    (∑ tape : Schedule (padded := padded) T,
        K.logged.liveTest (s,[]) (K.progressEvent (sites := sites)) tape j) /
        Fintype.card (Schedule (padded := padded) T) =
      atSlot (K.logged.pathWeight (s,[]))
        (fun t => trace (sites := sites) K.positive t.1 t.2) j := by
  classical
  unfold atSlot
  rw [Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro tape _
  have he := congrArg (PMF.map (fun p => K.progressEvent (sites := sites) p.1 (tape j) p.2))
    (K.logged.checkpoint_marginal (s,[]) tape j)
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at he
  unfold liveTest checkpointTest
  rw [← he, ← eventProb_apply, eventProb, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro out _
  by_cases hp : Uncovered (trace (sites := sites) K.positive tape out) j
  · simp only [K.progress_before, hp, ite_true, pathWeight]
  · simp only [K.progress_before, hp, ite_false, zero_div]

end Kernel

namespace Quantum

open ProverInstruments

variable {d : ℕ} {O : Type} [Fintype O]

private def enumeration : O ≃ Fin (Fintype.card O) := Fintype.equivFin O

private def action (I : Instrument O d) : Action Unit d where
  outcomes := Fintype.card O
  instrument := {
    rank o := I.rank (enumeration.symm o)
    kraus o j := I.kraus (enumeration.symm o) j
    complete := (Equiv.sum_comp (enumeration (O := O)).symm
      (fun o => ∑ j, (I.kraus o j)ᴴ * I.kraus o j)).trans I.complete }
  report _ := none

def law (I : Instrument O d) (ρ : State d) : PMF O :=
  ((action I).outcomeLaw ρ).map (enumeration (O := O)).symm

def posterior (I : Instrument O d) (ρ : State d) (o : O) : State d :=
  (action I).posterior ρ (enumeration o)

private def operation (I : Instrument O d) (ρ : State d) (o : O) : Operator d :=
  ∑ j, I.kraus o j * ρ.density * (I.kraus o j)ᴴ

private theorem law_unmap (I : Instrument O d) (ρ : State d) (o : O) :
    law I ρ o = (action I).outcomeLaw ρ (enumeration o) := by
  classical
  let p : PMF (Fin (Fintype.card O)) := (action I).outcomeLaw ρ
  change (p.map enumeration.symm) o = p (enumeration o)
  rw [PMF.map_apply, tsum_eq_single (enumeration o)]
  · simp
  · intro i hi
    have h : o ≠ (enumeration (O := O)).symm i := fun he => hi ((enumeration.eq_symm_apply.mp he).symm)
    simp [h]

theorem law_apply (I : Instrument O d) (ρ : State d) (o : O) :
    law I ρ o =
      ENNReal.ofReal (∑ j, I.kraus o j * ρ.density * (I.kraus o j)ᴴ).trace.re := by
  rw [law_unmap]
  change ENNReal.ofReal (operation I ρ (enumeration.symm (enumeration o))).trace.re =
    ENNReal.ofReal (operation I ρ o).trace.re
  rw [Equiv.symm_apply_apply]

theorem posterior_weight (I : Instrument O d) (ρ : State d) (o : O) :
    (law I ρ o).toReal • (posterior I ρ o).density =
      ∑ j, I.kraus o j * ρ.density * (I.kraus o j)ᴴ := by
  have h := (action I).weighted_posterior ρ (enumeration o)
  change ((action I).outcomeLaw ρ (enumeration o)).toReal •
    (posterior I ρ o).density = operation I ρ (enumeration.symm (enumeration o)) at h
  rw [Equiv.symm_apply_apply, ← law_unmap] at h
  exact h

def rotate (U : unitaryGroup (Fin d) ℂ) (ρ : State d) : State d where
  density := (U : Operator d) * ρ.density * (U : Operator d)ᴴ
  positive := ρ.positive.mul_mul_conjTranspose_same _
  normalized := by
    have h : (U : Operator d)ᴴ * (U : Operator d) = 1 := Unitary.coe_star_mul_self U
    rw [Matrix.trace_mul_cycle, h, Matrix.one_mul, ρ.normalized]

private def projector [DecidableEq O] (read : Fin d → O) (a : O) : Operator d :=
  diagonal fun j => if read j = a then 1 else 0

omit [Fintype O] in
private theorem projector_adjoint [DecidableEq O] (read : Fin d → O) (a : O) :
    (projector read a)ᴴ = projector read a := by
  rw [projector, Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  by_cases h : read j = a <;> simp [h]

omit [Fintype O] in
private theorem projector_sq [DecidableEq O] (read : Fin d → O) (a : O) :
    projector read a * projector read a = projector read a := by
  rw [projector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : read j = a <;> simp [h]

/-- A coarse projective measurement calculates just the record. No full
opening or witness is measured during a continuing recorder cycle. -/
def measure [DecidableEq O] (read : Fin d → O) : Instrument O d where
  rank _ := 1
  kraus a _ := projector read a
  complete := by
    simp only [Fintype.sum_unique, projector_adjoint, projector_sq]
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [projector, Matrix.sum_apply]
    · simp [projector, Matrix.sum_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private theorem measure_trace [DecidableEq O] (read : Fin d → O) (ρ : State d) (a : O) :
    (∑ j, (measure read).kraus a j * ρ.density * ((measure read).kraus a j)ᴴ).trace.re =
      ∑ j, if read j = a then (ρ.density j j).re else 0 := by
  change (∑ _ : Fin 1, projector read a * ρ.density * (projector read a)ᴴ).trace.re = _
  simp only [Fintype.sum_unique, projector, Matrix.trace, Matrix.diag, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : read j = a <;> simp [h]

/-- The fresh terminal run measures a full basis outcome only after the
recorder has stopped. -/
def basis (ρ : State d) : PMF (Fin d) := law (measure id) ρ

theorem basis_apply (ρ : State d) (j : Fin d) : basis ρ j = ENNReal.ofReal (ρ.density j j).re := by
  rw [basis, law_apply, measure_trace]
  simp [eq_comm]

/-- Readout equivalence for the two uses of the same prepared state.
This equality is between laws only. The coarse state is retained for repair. -/
theorem measure_law [DecidableEq O] (read : Fin d → O) (ρ : State d) :
    law (measure read) ρ = (basis ρ).map read := by
  classical
  ext a
  rw [law_apply, measure_trace, PMF.map_apply, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => show 0 ≤
      if read j = a then (ρ.density j j).re else 0 from by
    split
    · exact (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := j))).1
    · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : read j = a
  · rw [ite_eq_left h, ite_eq_left h.symm, basis_apply]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ENNReal.ofReal_zero]

end Quantum

namespace Recorder

open ProverInstruments

/-- The saved estimates and repair are actual instruments. The shared
lookahead gate acts on the complete padded workspace. The protected
transcripts determine the heavy sets used solely to score outcomes. -/
structure Operations (sites padded d estimates seeds indices fingerprints : ℕ) (Image : Type) where
  estimate : Instrument (Option (Fin estimates)) d
  lookahead : unitaryGroup (Fin d) ℂ
  accepted : Fin d → Bool
  index : Fin sites → Fin d → Fin indices
  image : Fin sites → Fin d → Image
  heavy : Fin sites → Fin indices → Finset Image
  fingerprint : Fin seeds → Image → Fin fingerprints
  repair : Fin estimates → Fin padded → Fin seeds →
    Option (Fin indices × Fin fingerprints) → Instrument Bool d

structure Memory (d : ℕ) where
  alive : Bool
  state : State d

abbrev Record (indices fingerprints : ℕ) := Option (Fin indices × Fin fingerprints)
abbrev Outcome (estimates seeds indices fingerprints : ℕ) :=
  Option (Fin estimates × Fin seeds × Record indices fingerprints × Bool)

namespace Operations

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

def read (c : Fin padded) (g : Fin seeds) (j : Fin d) : Record indices fingerprints :=
  if h : c.val < sites then
    let q : Fin sites := ⟨c.val, h⟩
    if R.accepted j then some (R.index q j, R.fingerprint g (R.image q j)) else none
  else none

def prepared (ρ : State d) (e : Fin estimates) : State d :=
  Quantum.rotate R.lookahead (Quantum.posterior R.estimate ρ (some e))

def repairedInput (ρ : State d) (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) : State d :=
  Quantum.rotate (star R.lookahead) (Quantum.posterior (Quantum.measure (R.read c g))
    (R.prepared ρ e) z)

def draw [Nonempty (Fin seeds)] (s : Memory d) (c : Fin padded) :
    PMF (Outcome estimates seeds indices fingerprints) :=
  if !s.alive then PMF.pure none else
    (Quantum.law R.estimate s.state).bind fun
      | none => PMF.pure none
      | some e => (PMF.uniformOfFintype (Fin seeds)).bind fun g =>
          (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e)).bind fun z =>
            (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z)).map
              (fun ok => some (e, g, z, ok))

def advance (s : Memory d) (c : Fin padded) :
    Outcome estimates seeds indices fingerprints → Memory d
  | none => ⟨false, s.state⟩
  | some (e, g, z, ok) => ⟨ok, Quantum.posterior (R.repair e c g z)
      (R.repairedInput s.state e c g z) ok⟩

def observed (o : Outcome estimates seeds indices fingerprints) : Option (Fin seeds × Record indices fingerprints) :=
  o.map fun r => (r.2.1, r.2.2.1)

/-- Analysis-only flag. The physical repair never calls it. -/
def positiveObserved (c : Fin padded) : Option (Fin seeds × Record indices fingerprints) → Option ℕ := by
  classical
  intro o
  exact match o with
    | some (g, some (z, fp)) =>
      if h : c.val < sites then
        if fp ∈ (R.heavy ⟨c.val,h⟩ z).image (R.fingerprint g) then some z.val else none
      else none
    | _ => none

def positive (c : Fin padded) (o : Outcome estimates seeds indices fingerprints) : Option ℕ :=
  R.positiveObserved c (observed o)

def kernel [Nonempty (Fin seeds)] : Kernel (Memory d)
    (Outcome estimates seeds indices fingerprints) padded where
  draw := R.draw
  advance := R.advance
  positive := R.positive

def fresh (s : Memory d) : PMF (Option (Fin d)) :=
  if !s.alive then PMF.pure none else
    (Quantum.law R.estimate s.state).bind fun
      | none => PMF.pure none
      | some e => (Quantum.basis (R.prepared s.state e)).map some

def stopEstimate (s : Memory d) : PMF (Option (Fin estimates × State d)) :=
  if !s.alive then PMF.pure none else
    (Quantum.law R.estimate s.state).map fun e =>
      e.map fun i => (i, Quantum.posterior R.estimate s.state (some i))

theorem fresh_eq (s : Memory d) :
    R.fresh s = (R.stopEstimate s).bind fun
      | none => PMF.pure none
      | some (_, ρ) => (Quantum.basis (Quantum.rotate R.lookahead ρ)).map some := by
  cases h : s.alive
  · simp [fresh, stopEstimate, h]
  · simp only [fresh, stopEstimate, h, Bool.not_true, Bool.false_eq_true, ite_false, PMF.bind_map]
    congr 1
    funext e
    cases e <;> rfl

/-- The controller at the private stop estimates then takes a fresh
terminal sample. It performs no measurement or repair at that slot. -/
def stopped [Nonempty (Fin seeds)] {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (s : Memory d) : PMF (Fin T × Option (Fin d)) :=
  R.kernel.withFreshStop s R.fresh

theorem read_heavy (c : Fin sites) (cp : Fin padded) (he : cp.val = c.val) (g : Fin seeds)
    (j : Fin d) (ha : R.accepted j = true)
    (hh : R.image c j ∈ R.heavy c (R.index c j)) :
    R.positiveObserved cp (some (g, R.read cp g j)) = some (R.index c j).val := by
  classical
  have h : cp.val < sites := he ▸ c.isLt
  have hc : (⟨cp.val, h⟩ : Fin sites) = c := Fin.ext he
  have hp : R.fingerprint g (R.image c j) ∈ (R.heavy c (R.index c j)).image (R.fingerprint g) :=
    Finset.mem_image.mpr ⟨_, hh, rfl⟩
  simp [read, positiveObserved, h, hc, ha, hp]

/-- The fresh marked basis law gives exactly the coarse record probabilities.
The live cycle retains only the coarse posterior and then repairs it. -/
theorem observed_law [Nonempty (Fin seeds)] (s : Memory d) (c : Fin padded) :
    (R.draw s c).map observed =
      (R.fresh s).bind fun
        | none => PMF.pure none
        | some j => (PMF.uniformOfFintype (Fin seeds)).map fun g => some (g, R.read c g j) := by
  cases ha : s.alive
  · simp [draw, fresh, ha, observed, PMF.pure_map]
  · simp only [draw, fresh, ha, Bool.not_true, Bool.false_eq_true, ite_false, PMF.map_bind,
      PMF.bind_bind]
    congr 1
    funext est
    cases est with
    | none => simp [observed, PMF.pure_map]
    | some e =>
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, observed, Option.map_some,
        PMF.bind_map, Quantum.measure_law]
      have erase (g : Fin seeds) (z : Record indices fingerprints) :
          (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z)).map
            (fun _ => some (g, z)) = PMF.pure (some (g,z)) := PMF.map_const _ _
      simp_rw [erase]
      rw [PMF.bind_comm]
      rfl

def newValue (previous next : Option ℕ) : Prop := next ≠ none ∧ next ≠ previous

def missed (c : Fin sites) (previous : Option ℕ) : Option (Fin d) → Prop
  | none => False
  | some j => R.accepted j = true ∧ R.image c j ∈ R.heavy c (R.index c j) ∧
      some (R.index c j).val ≠ previous

/-- Every accepted heavy opening is detected as positive for every seed,
and if its index is missing from the saved singleton it is new. -/
theorem miss_le_record [Nonempty (Fin seeds)] (s : Memory d) (c : Fin sites) (cp : Fin padded)
    (hc : cp.val = c.val) (previous : Option ℕ) :
    eventProb (R.fresh s) (R.missed c previous) ≤
      eventProb (R.draw s cp) (fun o => newValue previous (R.positive cp o)) := by
  classical
  let f (o : Option (Fin d)) : Bool := decide (R.missed c previous o)
  let g (o : Option (Fin seeds × Record indices fingerprints)) : Bool :=
    decide (newValue previous (R.positiveObserved cp o))
  have toReal_event {X : Type} [Fintype X] (μ : PMF X) (p : X → Prop) :
      eventProb μ p = (μ.map (fun x => decide (p x)) true).toReal := by
    unfold eventProb
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun x _ => by
        by_cases h : p x <;> simp [h]
    · intro x _
      split
      · exact μ.apply_ne_top _
      · simp
  rw [toReal_event, toReal_event]
  change ((R.fresh s).map f true).toReal ≤ ((R.draw s cp).map (g ∘ observed) true).toReal
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← PMF.map_comp, R.observed_law, PMF.map_bind, PMF.map_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro o
  by_cases p : R.missed c previous o
  · have ho : true = f o := by simp [f, p]
    rw [ite_eq_left ho]
    cases o with
    | none => exact p.elim
    | some j =>
      obtain ⟨ha, hh, hm⟩ := p
      rw [PMF.map_comp]
      have hb : (g ∘ fun b => some (b, R.read cp b j)) = Function.const (Fin seeds) true := by
        funext seed
        change decide (newValue previous (R.positiveObserved cp (some (seed, R.read cp seed j)))) =
          true
        rw [R.read_heavy c cp hc seed j ha hh]
        simp [newValue, hm]
      rw [hb, PMF.map_const, PMF.pure_apply_self, mul_one]
  · have ho : true ≠ f o := by simp [f, p]
    rw [ite_eq_right ho]
    exact zero_le

def missProgram [Nonempty (Fin seeds)]
    (p : Memory d × Kernel.Log (padded := padded) (Outcome := Outcome estimates seeds indices fingerprints))
    (c : Fin sites) : PMF Bool := by
  classical
  exact (R.fresh p.1).map fun o => decide (R.missed c (R.kernel.savedLog p.2 c) o)

private theorem localProgress [Nonempty (Fin seeds)] (pad : sites ≤ padded)
    (p : Memory d × Kernel.Log (padded := padded) (Outcome := Outcome estimates seeds indices fingerprints))
    (c : Fin sites) :
    R.missProgram p c true ≤
      ((R.kernel.logged.draw p (c.castLE pad)).map
        (R.kernel.progressEvent (sites := sites) p (c.castLE pad))) true := by
  classical
  apply (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  unfold missProgram
  change ((R.fresh p.1).map (fun x => decide (R.missed c (R.kernel.savedLog p.2 c) x)) true).toReal ≤
    ((R.draw p.1 (c.castLE pad)).map (R.kernel.progressEvent (sites := sites) p (c.castLE pad)) true).toReal
  rw [← eventProb_apply, ← eventProb_apply]
  have hlo (o : Outcome estimates seeds indices fingerprints) :
      R.kernel.progressEvent (sites := sites) p (c.castLE pad) o = true ↔
        newValue (R.kernel.savedLog p.2 c) (R.positive (c.castLE pad) o) := by
    cases ho : R.positive (c.castLE pad) o with
    | none => simp [Kernel.progressEvent, Kernel.entry, trace, kernel, ho, newValue]
    | some z =>
      simp [Kernel.progressEvent, Kernel.entry, trace, kernel, ho, newValue]
      exact ⟨fun h => Ne.symm (of_decide_eq_true h), fun h => decide_eq_true (Ne.symm h)⟩
  simp only [decide_eq_true_eq, hlo]
  exact R.miss_le_record p.1 c (c.castLE pad) rfl _

/-- Source progress is the total fresh heavy miss probability before
paying for the independent padded source choice. -/
def heavyAt [Nonempty (Fin seeds)] {T : ℕ} (s : Memory d) (j : Fin T) : ℝ :=
  R.kernel.logged.heavyMiss (s, []) R.missProgram j

theorem heavyAt_le [Nonempty (Fin seeds)] {T : ℕ} (s : Memory d) (pad : sites ≤ padded)
    (j : Fin T) :
    R.heavyAt s j ≤ (padded : ℝ) *
      atSlot (R.kernel.logged.pathWeight (s, []))
        (fun t => trace (sites := sites) R.positive t.1 t.2) j := by
  have h := R.kernel.logged.heavyMiss_le_live (s, []) R.missProgram
    (R.kernel.progressEvent (sites := sites)) pad (R.localProgress pad) j
  rwa [R.kernel.progress_realizes_atSlot] at h

def leafMiss [Nonempty (Fin seeds)] (s : Memory d) (T : ℕ) : ℝ :=
  (∑ j : Fin T, R.heavyAt s j) / (T : ℝ)

def pairProbability [Nonempty (Fin seeds)] (s : Memory d) (T : ℕ) : ℝ :=
  (∑ ij : Fin T × Fin T, ∑ c, R.kernel.logged.forcedProb (sites := sites) (s, []) ij c) /
    ((T : ℝ)^2 * padded)

/-- Return the retained classical log with the fresh terminal basis sample. -/
def stoppedWithLog [Nonempty (Fin seeds)] {T : ℕ} [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (s : Memory d) : PMF (Fin T × (Kernel.Log (padded := padded)
      (Outcome := Outcome estimates seeds indices fingerprints) × Option (Fin d))) :=
  R.kernel.logged.withFreshStop (s,[]) (fun h => (R.fresh h.1).map (h.2, ·))

def testsMiss [Nonempty (Fin seeds)] {T : ℕ} (c : Fin sites)
    (r : Fin T × (Kernel.Log (padded := padded)
      (Outcome := Outcome estimates seeds indices fingerprints) × Option (Fin d))) : Bool := by
  classical
  exact decide (R.missed c (R.kernel.savedLog r.2.1 c) r.2.2)

/-- The numeric stop average reads the same fresh outcome and the same
earlier records as the implemented stop experiment. -/
theorem leafMiss_eq_stopped [Nonempty (Fin seeds)] {T : ℕ}
    [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) :
    R.leafMiss s T = ∑ c, (((R.stoppedWithLog s).map (R.testsMiss (T := T) c)) true).toReal := by
  classical
  have h (c : Fin sites) :
      (R.stoppedWithLog s).map (R.testsMiss (T := T) c) =
        (PMF.uniformOfFintype (Fin T)).bind fun j =>
          (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
            (R.kernel.logged.checkpoint (s, []) T tape j).bind fun p => R.missProgram p c := by
    simp only [stoppedWithLog, Kernel.withFreshStop, PMF.map_bind, PMF.map_comp, Function.comp_def,
      testsMiss, missProgram]
  simp_rw [h, uniform_average]
  unfold leafMiss heavyAt Kernel.heavyMiss Kernel.checkpointTest
  simp only [Fintype.card_fin]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_div]

/-- Execute the forced run after drawing the two slots and a padded
source. The flags do not participate in the repair. -/
def sampledPair [Nonempty (Fin seeds)] (s : Memory d) (T : ℕ)
    [Nonempty (Fin T)] [Nonempty (Fin padded)] : PMF Bool := by
  classical
  exact (PMF.uniformOfFintype (Fin T × Fin T)).bind fun ij =>
    (PMF.uniformOfFintype (Fin padded)).bind fun c =>
      if ij.1 < ij.2 ∧ c.val < sites then
        (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
          let fixed := force tape ij.1 ij.2 c
          (R.kernel.logged.run (s,[]) T fixed).map fun out =>
            decide (DistinctPair (trace (sites := sites) R.positive fixed out) ij.1 ij.2)
      else PMF.pure false

theorem pairProbability_eq_sampled [Nonempty (Fin seeds)] (s : Memory d) (T : ℕ)
    [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    R.pairProbability s T = (R.sampledPair s T true).toReal := by
  classical
  unfold sampledPair pairProbability
  rw [uniform_average]
  simp only [uniform_average]
  have h (ij : Fin T × Fin T) (c : Fin padded) :
      ((if ij.1 < ij.2 ∧ c.val < sites then
        (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
          let fixed := force tape ij.1 ij.2 c
          (R.kernel.logged.run (s,[]) T fixed).map fun out =>
            decide (DistinctPair (trace (sites := sites) R.positive fixed out) ij.1 ij.2)
        else PMF.pure false) true).toReal =
      R.kernel.logged.forcedProb (sites := sites) (s,[]) ij c := by
    by_cases hv : ij.1 < ij.2 ∧ c.val < sites
    · rw [ite_eq_left hv, uniform_average, Kernel.forcedProb, ite_eq_left hv]
      congr 1
      apply Finset.sum_congr rfl
      intro tape _
      rw [← eventProb_apply]
      simp only [decide_eq_true_eq, Kernel.rawPair, Kernel.logged, kernel]
    · rw [ite_eq_right hv, Kernel.forcedProb, ite_eq_right hv]
      simp [PMF.pure_apply]
  simp_rw [h]
  rw [← Finset.sum_div, div_div]
  simp [pow_two, mul_comm]

private def pathIndex (T : ℕ) : Fin (Fintype.card
    ((Fin T → Fin padded) × (Fin T → Outcome estimates seeds indices fingerprints))) ≃
    ((Fin T → Fin padded) × (Fin T → Outcome estimates seeds indices fingerprints)) :=
  (Fintype.equivFin _).symm

/-- The recorder certifies the numeric counting API from its actual
stopped and forced trajectories. The same path weights include all
estimate failures, repair failures and padded selections. -/
def sourceRecording [Nonempty (Fin seeds)] (s : Memory d) (T : ℕ) (slots : 0 < T)
    (padding : 0 < padded) (pad : sites ≤ padded) :
    SourceRecordingAt ((padded : ℝ) * sites / T) (T : ℝ) (R.pairProbability s T) where
  slots := T
  slots_pos := slots
  slots_eq := rfl
  sources := sites
  padded := padded
  padded_pos := padding
  padded_ge := pad
  paths := Fintype.card ((Fin T → Fin padded) × (Fin T → Outcome estimates seeds indices fingerprints))
  weight ω := R.kernel.logged.pathWeight (s, []) (pathIndex T ω)
  weight_nonneg ω := R.kernel.logged.pathWeight_nonneg (s, []) (pathIndex T ω)
  weight_sum :=
    ((pathIndex T).sum_comp (R.kernel.logged.pathWeight (s, []))).trans_le
      (R.kernel.logged.pathWeight_sum (s, []) padding).le
  trace ω := trace (sites := sites) R.positive (pathIndex T ω).1 (pathIndex T ω).2
  heavyMiss := R.heavyAt s
  leafMiss := R.leafMiss s T
  stopLaw := rfl
  sourceSelection j := by
    classical
    let term (x : (Fin T → Fin padded) × (Fin T → Outcome estimates seeds indices fingerprints)) :=
      if Uncovered (trace (sites := sites) R.positive x.1 x.2) j
      then R.kernel.logged.pathWeight (s,[]) x else 0
    change R.heavyAt s j ≤ (padded : ℝ) * ∑ ω, term (pathIndex T ω)
    rw [(pathIndex T).sum_comp term]
    exact R.heavyAt_le s pad j
  forced ij c := ⟨R.kernel.logged.forcedProb (sites := sites) (s, []) ij c,
    R.kernel.logged.forcedProb_range (sites := sites) (s, []) padding ij c⟩
  ordinaryPairLaw ij := by
    classical
    let term (x : (Fin T → Fin padded) × (Fin T → Outcome estimates seeds indices fingerprints)) :=
      if DistinctPair (trace (sites := sites) R.positive x.1 x.2) ij.1 ij.2
      then R.kernel.logged.pathWeight (s,[]) x else 0
    change (∑ ω, term (pathIndex T ω)) = _
    rw [(pathIndex T).sum_comp term]
    exact R.kernel.logged.ordinaryPairLaw (sites := sites) (s, []) padding ij
  sampledPairLaw := rfl
  sampleBudget := le_rfl

end Operations
end Recorder

end
end OwfCommit.SourceStopExecution
