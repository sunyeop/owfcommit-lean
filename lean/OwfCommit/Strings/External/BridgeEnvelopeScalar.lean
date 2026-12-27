import OwfCommit.Strings.External.BridgeEnvelope
import OwfCommit.Strings.External.Bridge

/-!
# What can be inferred from generated length schedules alone

For arbitrary nonnegative arrays, negligible values along each generated
schedule imply a common negligible bound exactly when the range of
lengths is bounded by a constant. Even a linear range admits a binary
array with a one in every row and eventually only zeros on each generated
schedule.

This is a statement about scalar arrays. Realizing such an array as the
advantage of a uniform sender would be an additional requirement.
-/
namespace OwfCommit.LengthBridge

open Filter
open scoped ENNReal
open StringCommitment (Generated)
open UniformWordMachine (Machine copyMachine)
open StackProgramUnary (ones)

variable {L : ℕ → ℕ}

private theorem fresh (k : ℕ) (prediction : ℕ → ℕ) :
    ∃ l, l ≤ k ∧ (0 < k → 0 < l) ∧ ∀ i, i+1 < k → l ≠ prediction i := by
  by_cases pos : 0 < k
  · have smaller : ((Finset.range (k-1)).image prediction).card < (Finset.Ioc 0 k).card := by
      apply lt_of_le_of_lt Finset.card_image_le
      rw [Finset.card_range, Nat.card_Ioc, Nat.sub_zero]
      omega
    obtain ⟨l, mem, other⟩ := Finset.exists_mem_notMem_of_card_lt_card smaller
    obtain ⟨positive, le⟩ := Finset.mem_Ioc.mp mem
    exact ⟨l, le, fun _ => positive, fun i small eq =>
      other (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), eq.symm⟩)⟩
  · exact ⟨0, Nat.zero_le _, fun h => (pos h).elim, fun i small => by omega⟩

/-- For each generator there is a threshold such that the diagonal
schedule avoids its output whenever `L n` exceeds that threshold. -/
theorem avoiding_schedule (L : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ L n) ∧ (∀ n, 0 < L n → 0 < m n) ∧
      ∀ g, Generated g → ∃ C, ∀ n, C < L n → m n ≠ g n := by
  let _ := SemanticUniformity.machine_countable
  let _ : Nonempty Machine := ⟨copyMachine⟩
  obtain ⟨enum, onto⟩ := exists_surjective_nat Machine
  let guess := fun n i => (((enum i).run n (ones n)).map (fun a => a.output.length)).getD 0
  choose m le pos avoids using fun n => fresh (L n) (guess n)
  refine ⟨m, le, pos, fun g generated => ?_⟩
  obtain ⟨M, run⟩ := generated_iff_length.mp generated
  obtain ⟨i, rfl⟩ := onto M
  refine ⟨i+1, fun n large => ?_⟩
  obtain ⟨a, ok, out⟩ := run n
  have equal : guess n i = g n := by simp [guess, ok, out]
  exact (avoids n i large).trans_eq equal

private def Peak (L : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < L n ∧ ∀ j, j < n → L j < L n

private theorem peaks (large : ∀ C, ∃ n, C < L n) :
    ∃ᶠ n in atTop, Peak L n := by
  apply frequently_atTop.mpr
  intro k
  let t := (Finset.range k).sup L
  let n := Nat.find (large t)
  have bigger : t < L n := Nat.find_spec (large t)
  have le : k ≤ n := by
    by_contra! lt
    exact bigger.not_ge (Finset.le_sup (f := L) (Finset.mem_range.mpr lt))
  refine ⟨n, le, (Nat.zero_le _).trans_lt bigger, fun j lt => ?_⟩
  exact (le_of_not_gt (Nat.find_min (large t) lt)).trans_lt bigger

private theorem negligible_zero_tail {u : ℕ → ℝ≥0∞} (zero : ∀ᶠ n in atTop, u n = 0) :
    Negligible u := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [zero] with n h
  rw [h]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) k

/-- Every unbounded envelope admits a scalar array that eventually
vanishes along each generated schedule but has no common negligible
majorant. Positive entries occur only at legal, nonempty lengths. -/
theorem scalar_diagonal (large : ∀ C, ∃ n, C < L n) :
    ∃ w : ℕ → ℕ → ℝ≥0∞, (∀ n l, w n l = 0 ∨ w n l = 1) ∧
      (∀ n, w n 0 = 0) ∧ (∀ n l, L n < l → w n l = 0) ∧
      (∀ g, Generated g → ∀ᶠ n in atTop, w n (g n) = 0) ∧
      (∃ m : ℕ → ℕ, (∀ n, m n ≤ L n) ∧ ∃ᶠ n in atTop, w n (m n) = 1) ∧
      ¬Envelope L w := by
  classical
  obtain ⟨m, le, pos, avoids⟩ := avoiding_schedule L
  let w : ℕ → ℕ → ℝ≥0∞ := fun n l => if Peak L n ∧ l = m n then 1 else 0
  have spikes : ∃ᶠ n in atTop, w n (m n) = 1 :=
    (peaks large).mono fun n high => ite_eq_left ⟨high, rfl⟩
  refine ⟨w, ?_, ?_, ?_, ?_, ⟨m, le, spikes⟩, ?_⟩
  · intro n l
    unfold w
    split <;> simp
  · intro n
    exact ite_eq_right (fun h => (pos n h.1.1).ne h.2)
  · intro n l out
    exact ite_eq_right (fun h : Peak L n ∧ l = m n => out.not_ge (h.2.trans_le (le n)))
  · intro g generated
    obtain ⟨C, avoid⟩ := avoids g generated
    obtain ⟨k, high⟩ := large C
    filter_upwards [eventually_gt_atTop k] with n lt
    exact ite_eq_right (fun h => avoid n (high.trans (h.1.2 k lt)) h.2.symm)
  · intro common
    have small := envelope_iff_schedules.mp common m le
    exact small.not_frequently_inv_pow_le 0 (spikes.mono fun n h => by simp [h])

/-- An exact scalar criterion. The premise even tests all generators,
including those that can leave the envelope at some parameters. -/
theorem scalar_inference_iff_bounded (L : ℕ → ℕ) :
    (∀ w : ℕ → ℕ → ℝ≥0∞, (∀ g, Generated g → Negligible (fun n => w n (g n))) →
      Envelope L w) ↔ ∃ C : ℕ, ∀ n, L n ≤ C := by
  constructor
  · intro inference
    by_contra! large
    obtain ⟨w, _, _, _, zero, _, no⟩ := scalar_diagonal large
    exact no (inference w fun g generated => negligible_zero_tail (zero g generated))
  · rintro ⟨C, bound⟩ w decay
    apply envelope_iff_eventually.mpr
    intro k
    have all : ∀ᶠ n in atTop, ∀ i : Fin (C+1), w n i.val < (↑(n+1) : ℝ≥0∞)⁻¹ ^ k :=
      eventually_all.mpr fun i => negligible_iff_eventually_lt_inv_pow.mp
        (decay (fun _ => i.val) (WordAlgorithmJoin.number (ArgumentImplementationJobs.unary_room id) _)) k
    filter_upwards [all] with n small
    exact fun l le => small ⟨l, Nat.lt_succ_of_le (le.trans (bound n))⟩

/-- In particular, the failure already occurs under the generated
linear bound n+1. A single legal positive length has weight one in
every row and every generated schedule eventually misses it. -/
theorem linear_scalar_example :
    ∃ (w : ℕ → ℕ → ℝ≥0∞) (m : ℕ → ℕ),
      (∀ n, 1 ≤ m n ∧ m n ≤ n+1) ∧
      (∀ n l, w n l = if l = m n then 1 else 0) ∧
      (∀ g, Generated g → Negligible (fun n => w n (g n))) ∧
      ¬Envelope (fun n => n+1) w := by
  obtain ⟨m, le, pos, avoids⟩ := avoiding_schedule (fun n => n+1)
  let w : ℕ → ℕ → ℝ≥0∞ := fun n l => if l = m n then 1 else 0
  refine ⟨w, m, fun n => ⟨pos n (Nat.succ_pos _), le n⟩, fun _ _ => rfl, ?_, ?_⟩
  · intro g generated
    obtain ⟨C, avoid⟩ := avoids g generated
    apply negligible_zero_tail
    filter_upwards [eventually_ge_atTop C] with n large
    exact ite_eq_right (Ne.symm (avoid n (Nat.lt_succ_of_le large)))
  · intro common
    have small := envelope_iff_schedules.mp common m le
    obtain ⟨n, low⟩ := (negligible_iff_eventually_lt_inv_pow.mp small 0).exists
    simp [w] at low

end OwfCommit.LengthBridge
