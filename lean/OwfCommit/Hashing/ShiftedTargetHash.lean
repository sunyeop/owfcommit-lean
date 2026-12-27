import OwfCommit.Commitment.GapAsymptotics
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Log

/-!
# Shared-shift target collisions

The stage-one law records the measured target and a label for its retained
conditional memory. The stage-two law gives the measured output conditioned
on that same label. The reduction preserves the conditional memory when it
changes the way the public shift is sampled.
-/

namespace OwfCommit.ShiftedTargetHash

open Filter
open scoped Classical ENNReal

noncomputable section

abbrev Blocks (d m : ℕ) := Fin m → Bits d

structure Game (d m : ℕ) where
  Key : Type
  Memory : Type
  keygen : PMF Key
  hash : Key → Bits d → List Bool
  first : PMF (Blocks d m × Memory)
  second : Key → Bits d → Blocks d m → Memory → PMF (Option (Blocks d m))

def shift {d : ℕ} (x s : Bits d) : Bits d := fun j => (x j).xor (s j)

@[simp] private theorem shift_twice {d : ℕ} (x s : Bits d) : shift x (shift x s) = s := by
  funext j
  simp [shift]

private theorem shift_left_injective {d : ℕ} (s : Bits d) : Function.Injective (shift · s) := by
  intro a b h
  funext j
  exact Bool.xor_left_inj.mp (congrFun h j)

private def shiftEquiv {d : ℕ} (x : Bits d) : Bits d ≃ Bits d where
  toFun := shift x
  invFun := shift x
  left_inv := shift_twice x
  right_inv := shift_twice x

private theorem map_uniform_equiv {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    have hba : b ≠ e a := fun h => ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm))
    simp [hba]
  · simp

private theorem uniform_bind_shift {d : ℕ} {α : Type*} (x : Bits d) (F : Bits d → PMF α) :
    (PMF.uniformOfFintype (Bits d)).bind (fun y => F (shift x y)) =
      (PMF.uniformOfFintype (Bits d)).bind F := by
  calc
    _ = ((PMF.uniformOfFintype (Bits d)).map (shiftEquiv x)).bind F := (PMF.bind_map ..).symm
    _ = _ := by rw [map_uniform_equiv]

namespace Game

variable {d m : ℕ} (G : Game d m)

/-- The common key and shift are applied to every block. Coordinate equality
of this output is exactly equality of the concatenation for fixed-size hashes. -/
def blockHash (K : G.Key) (s : Bits d) (x : Blocks d m) : Fin m → List Bool :=
  fun i => G.hash K (shift (x i) s)

structure Outcome where
  key : G.Key
  shift : Bits d
  target : Blocks d m
  candidate : Option (Blocks d m)

def outcomes : PMF G.Outcome :=
  G.first.bind fun (x, memory) => G.keygen.bind fun K =>
    (PMF.uniformOfFintype (Bits d)).bind fun s =>
      (G.second K s x memory).map fun candidate => ⟨K, s, x, candidate⟩

def accepts (o : G.Outcome) : Prop :=
  match o.candidate with
  | none => False
  | some x' => x' ≠ o.target ∧ G.blockHash o.key o.shift x' = G.blockHash o.key o.shift o.target

def blockSuccess : ℝ≥0∞ := G.outcomes.toOuterMeasure {o | G.accepts o}

def blockExperiment : PMF Bool :=
  G.first.bind fun (x, memory) => G.keygen.bind fun K =>
    (PMF.uniformOfFintype (Bits d)).bind fun s =>
      (G.second K s x memory).map fun candidate => decide (G.accepts ⟨K, s, x, candidate⟩)

theorem blockExperiment_true : G.blockExperiment true = G.blockSuccess := by
  have h : G.blockExperiment = G.outcomes.map (fun o => decide (G.accepts o)) := by
    simp only [blockExperiment, outcomes, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [h, blockSuccess, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext o
  simp

def baseAccept (K : G.Key) (y : Bits d) : Option (Bits d) → Bool
  | none => false
  | some y' => decide (y' ≠ y ∧ G.hash K y' = G.hash K y)

private def project (i : Fin m) (s : Bits d) (candidate : Option (Blocks d m)) : Option (Bits d) :=
  candidate.map fun x' => shift (x' i) s

private def acceptsAt (i : Fin m) (o : G.Outcome) : Bool :=
  G.baseAccept o.key (shift (o.target i) o.shift) (project i o.shift o.candidate)

private def realTrial (i : Fin m) (y : Bits d) (K : G.Key) : PMF (Option (Bits d)) :=
  G.first.bind fun (x, memory) =>
    let s := shift (x i) y
    (G.second K s x memory).map (project i s)

/-- Run stage one after receiving the key, and use the same memory in stage two.
The target was chosen before the key. Padded indices abort. -/
def reduce {pad : ℕ} (i : Fin pad) (y : Bits d) (K : G.Key) : PMF (Option (Bits d)) :=
  if hi : i.val < m then G.realTrial ⟨i.val, hi⟩ y K else PMF.pure none

def baseExperiment (pad : ℕ) [NeZero pad] : PMF Bool :=
  (PMF.uniformOfFintype (Bits d)).bind fun y => G.keygen.bind fun K =>
    (PMF.uniformOfFintype (Fin pad)).bind fun i =>
      (G.reduce i y K).map (G.baseAccept K y)

def baseSuccess (pad : ℕ) [NeZero pad] : ℝ≥0∞ := G.baseExperiment pad true

private def trial (i : Fin pad) : PMF Bool :=
  (PMF.uniformOfFintype (Bits d)).bind fun y => G.keygen.bind fun K =>
    (G.reduce i y K).map (G.baseAccept K y)

private theorem baseSuccess_eq (pad : ℕ) [NeZero pad] :
    G.baseSuccess pad = (pad : ℝ≥0∞)⁻¹ * ∑ i : Fin pad, G.trial i true := by
  have hreorder : G.baseExperiment pad = (PMF.uniformOfFintype (Fin pad)).bind G.trial := by
    unfold baseExperiment trial
    calc
      _ = (PMF.uniformOfFintype (Bits d)).bind (fun y =>
          (PMF.uniformOfFintype (Fin pad)).bind fun i =>
            G.keygen.bind fun K => (G.reduce i y K).map (G.baseAccept K y)) := by
        congr 1
        funext y
        apply PMF.bind_comm
      _ = _ := PMF.bind_comm ..
  rw [baseSuccess, hreorder, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]

private theorem trial_eq_map {pad : ℕ} (i : Fin pad) (hi : i.val < m) :
    G.trial i = G.outcomes.map (G.acceptsAt ⟨i.val, hi⟩) := by
  let j : Fin m := ⟨i.val, hi⟩
  have hchange (K : G.Key) (x : Blocks d m) (memory : G.Memory) (y : Bits d) :
      ((G.second K (shift (x j) y) x memory).map (project j (shift (x j) y))).map
          (G.baseAccept K y) =
        (G.second K (shift (x j) y) x memory).map
          (fun candidate => G.acceptsAt j ⟨K, shift (x j) y, x, candidate⟩) := by
    rw [PMF.map_comp]
    congr 1
    funext candidate
    simp [acceptsAt]
  calc
    G.trial i = G.keygen.bind (fun K => G.first.bind fun (x, memory) =>
        (PMF.uniformOfFintype (Bits d)).bind fun y =>
          ((G.second K (shift (x j) y) x memory).map (project j (shift (x j) y))).map
            (G.baseAccept K y)) := by
      simp only [trial, reduce, hi, dite_true, realTrial, PMF.map_bind]
      rw [PMF.bind_comm (PMF.uniformOfFintype (Bits d)) G.keygen]
      congr 1
      funext K
      apply PMF.bind_comm
    _ = G.keygen.bind (fun K => G.first.bind fun (x, memory) =>
        (PMF.uniformOfFintype (Bits d)).bind fun s => (G.second K s x memory).map
          (fun candidate => G.acceptsAt j ⟨K, s, x, candidate⟩)) := by
      congr 1
      funext K
      congr 1
      funext xm
      obtain ⟨x, memory⟩ := xm
      let F : Bits d → PMF Bool := fun s =>
        (G.second K s x memory).map (fun candidate => G.acceptsAt j ⟨K, s, x, candidate⟩)
      exact (congrArg ((PMF.uniformOfFintype (Bits d)).bind)
        (funext (hchange K x memory))).trans (uniform_bind_shift (x j) F)
    _ = _ := by
      simp only [outcomes, PMF.map_bind, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm ..

private def paddedEvent {pad : ℕ} (i : Fin pad) : Set G.Outcome :=
  {o | if hi : i.val < m then G.acceptsAt ⟨i.val, hi⟩ o = true else False}

private theorem trial_mass {pad : ℕ} (i : Fin pad) :
    G.outcomes.toOuterMeasure (G.paddedEvent i) = G.trial i true := by
  by_cases hi : i.val < m
  · rw [G.trial_eq_map i hi, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext o
    simp [paddedEvent, hi]
  · have h : G.paddedEvent i = ∅ := by ext o; simp [paddedEvent, hi]
    simp [h, trial, reduce, hi, baseAccept]

private theorem accepts_subset (pad : ℕ) (hpad : m ≤ pad) :
    {o | G.accepts o} ⊆ ⋃ i : Fin pad, G.paddedEvent i := by
  intro o ho
  cases o with
  | mk K s x candidate =>
    cases candidate with
    | none => exact False.elim ho
    | some x' =>
      change x' ≠ x ∧ G.blockHash K s x' = G.blockHash K s x at ho
      obtain ⟨j, hne⟩ := Function.ne_iff.mp ho.1
      let i : Fin pad := ⟨j.val, j.isLt.trans_le hpad⟩
      have hhash := congrFun ho.2 j
      change G.hash K (shift (x' j) s) = G.hash K (shift (x j) s) at hhash
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change (if hi : j.val < m then G.acceptsAt ⟨j.val, hi⟩ ⟨K, s, x, some x'⟩ = true
        else False)
      simp only [j.isLt, dite_true, Fin.eta, acceptsAt, project, Option.map_some, baseAccept,
        decide_eq_true_eq]
      exact ⟨fun he => hne (shift_left_injective s he), hhash⟩

/-- A changed block vector with equal hashes has a changed coordinate with an
equal hash. Uniformly guessing a coordinate in the padded range loses at
most that range's cardinality. -/
theorem blockSuccess_div_le_baseSuccess (pad : ℕ) [NeZero pad] (hpad : m ≤ pad) :
    G.blockSuccess / (pad : ℝ≥0∞) ≤ G.baseSuccess pad := by
  have hsum : G.blockSuccess ≤ ∑ i : Fin pad, G.trial i true := calc
    _ ≤ G.outcomes.toOuterMeasure (⋃ i : Fin pad, G.paddedEvent i) :=
      G.outcomes.toOuterMeasure.mono (G.accepts_subset pad hpad)
    _ ≤ ∑ i : Fin pad, G.outcomes.toOuterMeasure (G.paddedEvent i) := by
      simpa only [tsum_fintype] using
        (MeasureTheory.measure_iUnion_le (μ := G.outcomes.toOuterMeasure)
          (G.paddedEvent (pad := pad)))
    _ = _ := Finset.sum_congr rfl fun i _ => G.trial_mass i
  rw [ENNReal.div_eq_inv_mul, G.baseSuccess_eq]
  exact mul_le_mul_right hsum _

end Game

/-- A base hash compressing `d` bits to `e` bits uses this many copies to
obtain a gap of at least `n`. -/
def compressionCopies (n d e : ℕ) : ℕ := n ⌈/⌉ (d - e)

theorem compressionCopies_le {n d e : ℕ} (h : e < d) : compressionCopies n d e ≤ n := by
  apply (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt h)).mpr
  calc
    n = 1 * n := (one_mul n).symm
    _ ≤ (d - e) * n := Nat.mul_le_mul_right n (by omega)

theorem compression_gap {n d e : ℕ} (h : e < d) :
    n ≤ compressionCopies n d e * d - compressionCopies n d e * e := by
  rw [← Nat.mul_sub_left_distrib, mul_comm]
  exact (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt h)).mp (le_refl (compressionCopies n d e))

theorem compression_width {n d e : ℕ} (h : e < d) : n ≤ compressionCopies n d e * d :=
  (compression_gap h).trans (Nat.sub_le _ _)

theorem compressionCopies_pos {n d e : ℕ} (hn : 0 < n) (h : e < d) :
    0 < compressionCopies n d e := by
  by_contra! he
  have hw := compression_width (n := n) h
  rw [Nat.eq_zero_of_le_zero he, zero_mul] at hw
  omega

theorem compressionCopies_eq_one {n d e : ℕ} (hn : 0 < n) (hgap : n ≤ d - e) :
    compressionCopies n d e = 1 := by
  have h : e < d := by omega
  apply le_antisymm _ (compressionCopies_pos hn h)
  exact (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt h)).mpr (by simpa using hgap)

/-- The power-of-two range makes the index distribution realizable by fair coins. -/
def paddedSize (m : ℕ) : ℕ := 2 ^ Nat.clog 2 m

instance (m : ℕ) : NeZero (paddedSize m) := ⟨by unfold paddedSize; positivity⟩

theorem le_paddedSize (m : ℕ) : m ≤ paddedSize m := Nat.le_pow_clog (by decide) m

theorem paddedSize_le_twice {m : ℕ} (hm : 0 < m) : paddedSize m ≤ 2 * m := by
  by_cases h : 1 < m
  · have hpos := Nat.clog_pos (b := 2) (by decide) h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    rw [hk, Nat.pred_succ] at hlt
    rw [paddedSize, hk, pow_succ, mul_comm (2 ^ k) 2]
    exact Nat.mul_le_mul_left 2 hlt.le
  · have he : m = 1 := by omega
    simp [he, paddedSize]

theorem Game.blockSuccess_div_le_paddedBaseSuccess {d m : ℕ} (G : Game d m) :
    G.blockSuccess / (paddedSize m : ℝ≥0∞) ≤ G.baseSuccess (paddedSize m) :=
  G.blockSuccess_div_le_baseSuccess (paddedSize m) (le_paddedSize m)

theorem paddedSize_compressionCopies_le {n d e : ℕ} (hn : 0 < n) (h : e < d) :
    paddedSize (compressionCopies n d e) ≤ (n + 1) ^ 2 := calc
  _ ≤ 2 * compressionCopies n d e := paddedSize_le_twice (compressionCopies_pos hn h)
  _ ≤ 2 * n := Nat.mul_le_mul_left 2 (compressionCopies_le h)
  _ ≤ 2 * (n + 1) := Nat.mul_le_mul_left 2 (Nat.le_succ n)
  _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
  _ = _ := (pow_two (n + 1)).symm

/-- Losing a polynomial factor preserves an inverse-polynomial lower bound on
an infinite subsequence, with one exponent for the entire subsequence. -/
theorem not_negligible_base_of_block {p q : ℕ → ℝ≥0∞} {pad : ℕ → ℕ}
    (hloss : ∀ᶠ n in atTop, p n / (pad n : ℝ≥0∞) ≤ q n)
    (hpoly : ∃ k : ℕ, ∀ᶠ n in atTop, pad n ≤ (n + 1) ^ k)
    (hp : ¬ Negligible p) : ¬ Negligible q := by
  obtain ⟨j, hj⟩ := not_negligible_iff_frequently_inv_pow_le.mp hp
  obtain ⟨k, hk⟩ := hpoly
  refine not_negligible_iff_frequently_inv_pow_le.mpr ⟨k + j, ?_⟩
  apply (hj.and_eventually (hloss.and hk)).mono
  rintro n ⟨hp', hloss', hk'⟩
  have hpad : (pad n : ℝ≥0∞) ≤ (↑(n + 1) : ℝ≥0∞) ^ k := by exact_mod_cast hk'
  apply le_trans ?_ hloss'
  rw [pow_add, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hpad) hp'

end

end OwfCommit.ShiftedTargetHash
