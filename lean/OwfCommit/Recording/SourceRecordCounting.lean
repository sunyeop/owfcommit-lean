import OwfCommit.Recording.RecordingCoverage
import Mathlib.Tactic.FieldSimp

/-!
# Counting missed records at a source

A missed positive record is either the first at its source or reports a different index from
that first record. Counting the resulting pairs and averaging over the stopping position
bounds the miss probability even when trials fail.
-/
namespace OwfCommit.SourceRecordCounting

open RecordingCoverage

noncomputable section

variable {r T : ℕ} {α Ω : Type*}

/-- Only positive records are retained. Both failure and a dummy source give
    none. Actual recorded indices may occur repeatedly. -/
abbrev Trace (r T : ℕ) (α : Type*) := Fin T → Option (Fin r × α)

def source (tr : Trace r T α) (j : Fin T) : Option (Fin r) :=
  (tr j).map Prod.fst

/-- The first positive record of this source in chronological order. -/
def First (tr : Trace r T α) (j : Fin T) : Prop := Fresh (source tr) j

def DistinctPair (tr : Trace r T α) (i j : Fin T) : Prop :=
  i < j ∧ source tr i ≠ none ∧ source tr i = source tr j ∧ tr i ≠ tr j

/-- A positive record either starts a source's singleton or differs from the
    index in the source's first positive record. -/
def Uncovered (tr : Trace r T α) (j : Fin T) : Prop :=
  First tr j ∨ ∃ i, First tr i ∧ DistinctPair tr i j

def orderedPairs (tr : Trace r T α) : Finset (Fin T × Fin T) := by
  classical exact Finset.univ.filter (fun p => DistinctPair tr p.1 p.2)

theorem first_count_le (tr : Trace r T α) :
    (positions (First tr)).card ≤ r := by
  classical
  let srcs := (Finset.univ : Finset (Fin r)).image some
  have hcard : srcs.card ≤ r :=
    (Finset.card_image_le).trans_eq (by simp)
  refine (Finset.card_le_card_of_injOn (t := srcs) (source tr) ?_ ?_).trans hcard
  · intro j hj
    have h := (mem_positions.mp hj).1
    cases he : source tr j with
    | none => exact (h he).elim
    | some c => exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  · intro i hi j hj hval
    rcases lt_trichotomy i j with h | h | h
    · exact ((mem_positions.mp hj).2 i h hval).elim
    · exact h
    · exact ((mem_positions.mp hi).2 j h hval.symm).elim

/-- Charge each missed positive record after the first one to a distinct
    ordered pair via its later slot. No independence of trial outcomes is used. -/
theorem path_count (tr : Trace r T α) :
    (positions (Uncovered tr)).card ≤ r + (orderedPairs tr).card := by
  classical
  have cover : positions (Uncovered tr) ⊆
      positions (First tr) ∪ (orderedPairs tr).image Prod.snd := by
    intro j hj
    rcases mem_positions.mp hj with h | ⟨i, _, hpair⟩
    · exact Finset.mem_union_left _ (mem_positions.mpr h)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair⟩, rfl⟩)
  exact ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (first_count_le tr) Finset.card_image_le)

def atSlot [Fintype Ω] (weight : Ω → ℝ) (tr : Ω → Trace r T α) (j : Fin T) : ℝ := by
  classical exact ∑ ω, if Uncovered (tr ω) j then weight ω else 0

def pairAt [Fintype Ω] (weight : Ω → ℝ) (tr : Ω → Trace r T α) (ij : Fin T × Fin T) : ℝ := by
  classical exact ∑ ω, if DistinctPair (tr ω) ij.1 ij.2 then weight ω else 0

theorem pair_count_eq_sum [Fintype Ω] (weight : Ω → ℝ) (tr : Ω → Trace r T α) :
    (∑ ω, weight ω * ((orderedPairs (tr ω)).card : ℝ)) =
      ∑ ij, pairAt weight tr ij := by
  classical
  unfold pairAt
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.sum_filter]
  simp [orderedPairs, nsmul_eq_mul, mul_comm]

/-- The finite laws to be realized by the quantum source recorder. Each
    sampling multiplier refers to the original subnormalized path weights.
    Padded source indices and slot pairs in the wrong order count as failures. -/
structure SourceRecordingAt (leafSample trials pair : ℝ) where
  slots : ℕ
  slots_pos : 0 < slots
  slots_eq : (slots : ℝ) = trials
  sources : ℕ
  padded : ℕ
  padded_pos : 0 < padded
  padded_ge : sources ≤ padded
  paths : ℕ
  weight : Fin paths → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω ≤ 1
  trace : Fin paths → Trace sources slots ℕ
  /-- Sum of the uncovered heavy opening probabilities at this virtual slot. -/
  heavyMiss : Fin slots → ℝ
  leafMiss : ℝ
  stopLaw : leafMiss = (∑ j, heavyMiss j) / slots
  /-- A fresh uniform source selection hits each heavy miss with probability
      at least 1/padded, since a heavy opening is positive for every seed. -/
  sourceSelection : ∀ j, heavyMiss j ≤ padded * atSlot weight trace j
  /-- Success on the remaining coins when both selected slots are assigned
      the specified source. Wrong slot order and dummy sources give failures. -/
  forced : (Fin slots × Fin slots) → Fin padded → Set.Icc (0 : ℝ) 1
  /-- In the ordinary run the two independent selections equal a given source
      with probability 1/padded²; unequal selections contribute no pair. -/
  ordinaryPairLaw : ∀ ij, pairAt weight trace ij =
    (∑ c, (forced ij c : ℝ)) / (padded : ℝ)^2
  /-- The extraction experiment samples two slots and one source uniformly. -/
  sampledPairLaw : pair =
    (∑ ij, ∑ c, (forced ij c : ℝ)) / ((slots : ℝ)^2 * padded)
  sampleBudget : (padded : ℝ) * sources / slots ≤ leafSample

theorem SourceRecordingAt.trials_nonneg {leafSample trials pair : ℝ}
    (L : SourceRecordingAt leafSample trials pair) : 0 ≤ trials := by
  rw [← L.slots_eq]
  exact Nat.cast_nonneg _

/-- Unconditioned pair counts count every ordered slot pair exactly once.
    The ordinary and forced experiments pay respectively for two independent
    sources and for one common source. -/
theorem SourceRecordingAt.pairCoupling {leafSample trials pair : ℝ}
    (L : SourceRecordingAt leafSample trials pair) :
    (∑ ω, L.weight ω * ((orderedPairs (L.trace ω)).card : ℝ)) =
      (L.slots : ℝ)^2 / L.padded * pair := by
  have hT : (0 : ℝ) < L.slots := by exact_mod_cast L.slots_pos
  have hP : (0 : ℝ) < L.padded := by exact_mod_cast L.padded_pos
  calc
    _ = ∑ ij, pairAt L.weight L.trace ij := pair_count_eq_sum _ _
    _ = (∑ ij, ∑ c, (L.forced ij c : ℝ)) / (L.padded : ℝ)^2 := by
      simp only [L.ordinaryPairLaw, Finset.sum_div]
    _ = (L.slots : ℝ)^2 / L.padded *
        ((∑ ij, ∑ c, (L.forced ij c : ℝ)) / ((L.slots : ℝ)^2 * L.padded)) := by
      field_simp
    _ = _ := congrArg (fun p => (L.slots : ℝ)^2 / L.padded * p) L.sampledPairLaw.symm

/-- The source-miss bound in the recording theorem, including traces with
    failures, repeated equal indices, and total weight less than one. -/
theorem SourceRecordingAt.bound {leafSample trials pair : ℝ}
    (L : SourceRecordingAt leafSample trials pair) :
    L.leafMiss ≤ leafSample + trials * pair := by
  classical
  have hT : (0 : ℝ) < L.slots := by exact_mod_cast L.slots_pos
  have hP : (0 : ℝ) < L.padded := by exact_mod_cast L.padded_pos
  have hsum : (∑ j, L.heavyMiss j) ≤ L.padded * ∑ j, atSlot L.weight L.trace j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => L.sourceSelection j)
  have hmiss : L.leafMiss ≤ L.padded *
      uniformStopMass L.weight (fun ω => Uncovered (L.trace ω)) := by
    rw [L.stopLaw, uniformStopMass]
    unfold atSlot at hsum
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum hT.le
  have hcount : (∑ ω, L.weight ω * ((positions (Uncovered (L.trace ω))).card : ℝ)) ≤
      (L.sources : ℝ) + ∑ ω, L.weight ω * ((orderedPairs (L.trace ω)).card : ℝ) := by
    calc
      _ ≤ ∑ ω, L.weight ω * ((L.sources : ℝ) + ((orderedPairs (L.trace ω)).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (L.weight_nonneg ω)
        exact_mod_cast path_count (L.trace ω)
      _ = (∑ ω, L.weight ω) * L.sources +
          ∑ ω, L.weight ω * ((orderedPairs (L.trace ω)).card : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := by
        exact add_le_add ((mul_le_mul_of_nonneg_right L.weight_sum
          (Nat.cast_nonneg L.sources)).trans_eq (one_mul _)) le_rfl
  rw [uniformStopMass_eq_weighted_count] at hmiss
  calc
    L.leafMiss ≤ _ := hmiss
    _ ≤ L.padded * (((L.sources : ℝ) +
        ∑ ω, L.weight ω * ((orderedPairs (L.trace ω)).card : ℝ)) / L.slots) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcount hT.le) hP.le
    _ = (L.padded : ℝ) * L.sources / L.slots + (L.slots : ℝ) * pair := by
      rw [L.pairCoupling]
      field_simp
    _ ≤ _ := add_le_add L.sampleBudget (congrArg (· * pair) L.slots_eq).le

end

end OwfCommit.SourceRecordCounting
