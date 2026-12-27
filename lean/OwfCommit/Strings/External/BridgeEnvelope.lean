import OwfCommit.Strings.External.BridgeBinding

/-!
# Exact criterion for binding at all externally supplied lengths

Fix a length bound L. A sender's operations, including its procedure
for computing the opening of a given position, must stay fixed as the
length varies. For each such sender the desired bound is uniform over
the lengths at a given n. It need not be uniform over senders.

Choosing a maximizing length below L is an argument about quantifiers.
The chosen schedule need not be computable. No algorithm is given the
maximizer, and no generator of L is assumed.
-/
namespace OwfCommit.LengthBridge

open Filter
open scoped ENNReal
open StringCommitment (Binding Uniform Public Generated Sender gap)
open FixedExecution (execution)

variable {P : BitProtocol} {m g L : ℕ → ℕ} {w : ℕ → ℕ → ℝ≥0∞}

/-- One negligible function bounds a two-parameter array on each row
from the empty length through L(n), inclusive. -/
def Envelope (L : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∃ η, Negligible η ∧ ∀ n l, l ≤ L n → w n l ≤ η n

/-- A maximizing schedule always exists since length zero is allowed. -/
theorem maximizing_schedule (L : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0∞) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ L n) ∧ ∀ n l, l ≤ L n → w n l ≤ w n (m n) := by
  have pick (n : ℕ) := Finset.exists_max_image (Finset.range (L n+1)) (w n)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  choose m member largest using pick
  exact ⟨m, fun n => Nat.le_of_lt_succ (Finset.mem_range.mp (member n)),
    fun n l le => largest n l (Finset.mem_range.mpr (Nat.lt_succ_of_le le))⟩

/-- One negligible bound for all lengths is equivalent to negligibility
along every bounded schedule. The reverse implication uses the schedule
of row maxima, which may be uncomputable. -/
theorem envelope_iff_schedules :
    Envelope L w ↔ ∀ m : ℕ → ℕ, (∀ n, m n ≤ L n) →
      Negligible (fun n => w n (m n)) := by
  constructor
  · rintro ⟨η, small, bound⟩ m le
    exact negligible_of_eventual_upper_bound small (Eventually.of_forall fun n => bound n _ (le n))
  · intro every
    obtain ⟨m, le, largest⟩ := maximizing_schedule L w
    exact ⟨_, every m le, largest⟩

/-- The threshold for a given inverse power must be independent of l. -/
theorem envelope_iff_eventually :
    Envelope L w ↔ ∀ k : ℕ, ∀ᶠ n in atTop, ∀ l, l ≤ L n →
      w n l < (↑(n+1) : ℝ≥0∞)⁻¹ ^ k := by
  constructor
  · rintro ⟨η, small, bound⟩ k
    filter_upwards [negligible_iff_eventually_lt_inv_pow.mp small k] with n h
    exact fun l le => (bound n l le).trans_lt h
  · intro all
    apply envelope_iff_schedules.mpr
    intro m le
    apply negligible_iff_eventually_lt_inv_pow.mpr
    intro k
    filter_upwards [all k] with n h
    exact h _ (le n)

/-- Only uniformity on openings through the largest legal index is
needed. The extension on indices outside the envelope is immaterial. -/
theorem uniform_resize_le {A : Sender m} {R : Response A}
    (uniform : Uniform (resize A R L)) (le : ∀ n, g n ≤ L n) :
    Uniform (resize A R g) := by
  refine ⟨uniform.width, uniform.cap, uniform.env, uniform.steps, uniform.length,
    uniform.send, uniform.report, uniform.prepare, uniform.read, ?_, uniform.accept⟩
  intro X r n u c t i j request I J
  exact uniform.opening i (fun x => Fin.castLE (le (n x)) (j x)) request I J

/-- Absolute gap after averaging the experiment at the single pair `(n,l)`.
Using a constant schedule outside this parameter does not affect the value. -/
noncomputable def advantageAt (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m)
    (R : Response A) (n l : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal |gap P (resize A R (fun _ => l)) n|

theorem advantageAt_schedule (P : BitProtocol) (A : Sender m) (R : Response A)
    (g : ℕ → ℕ) (n : ℕ) :
    advantageAt P A R n (g n) = ENNReal.ofReal |gap P (resize A R g) n| := by
  have eq := resize_gap P (A := resize A R g) (response := R)
    (g := fun _ => g n) (n := n) (fun _ _ _ _ _ => rfl) rfl
  rw [eq]
  rfl

/-- If a schedule below `L` has a generator, apply the direct bit reduction
to the sender restricted to that schedule. -/
theorem generated_slice (ok : Public P) (single : CollapseBinding execution P)
    {A : Sender m} {R : Response A} (uniform : Uniform (resize A R L))
    (generated : Generated g) (le : ∀ n, g n ≤ L n) :
    Negligible (fun n => advantageAt P A R n (g n)) := by
  simp only [advantageAt_schedule]
  exact StringCommitment.binding ok generated single _ (uniform_resize_le uniform le)

/-- Uniformity is required only of the single sender at the full bound.
The base sender supplies the fixed operations. Its original opening is
replaced by R, which is used unchanged for all lengths. -/
def SimultaneousBinding (P : BitProtocol) (L : ℕ → ℕ) : Prop :=
  ∀ {base : ℕ → ℕ} (A : Sender base) (R : Response A),
    Uniform (resize A R L) → Envelope L (advantageAt P A R)

/-- Exactly the same bit protocol, length convention, verification and
measurement are used on the two sides. No cryptographic premise is needed. -/
theorem binding_iff_envelope :
    (∀ m : ℕ → ℕ, (∀ n, m n ≤ L n) → Binding P m) ↔ SimultaneousBinding P L := by
  constructor
  · intro every base A R uniform
    apply envelope_iff_schedules.mpr
    intro m le
    simp only [advantageAt_schedule]
    exact every m le _ (uniform_resize_le uniform le)
  · intro common m le A a
    obtain ⟨R, correct, uniform⟩ := extend_sender a
    have small := envelope_iff_schedules.mp (common A R (uniform L)) m le
    have eq (n : ℕ) : advantageAt P A R n (m n) = ENNReal.ofReal |gap P A n| := by
      rw [advantageAt_schedule, resize_gap P correct (n := n) (g := m) rfl]
    simp only [eq] at small
    exact small

/-- Equivalently, quantify over senders typed at L with a total response
that agrees on all of their valid positions. No uniformity or running
time is required of the response on positions beyond L. -/
theorem binding_iff_full_sender :
    (∀ m : ℕ → ℕ, (∀ n, m n ≤ L n) → Binding P m) ↔
      ∀ (A : Sender L) (R : Response A), Uniform A → Agrees A R →
        ∃ η, Negligible η ∧ ∀ n l, l ≤ L n →
          ENNReal.ofReal |gap P (resize A R (fun _ => l)) n| ≤ η n := by
  rw [binding_iff_envelope]
  constructor
  · intro common A R a correct
    have same : resize A R L = A := by
      have e : (fun n t c i (j : Fin (L n)) => R n t c i j.val) = A.opening :=
        funext fun n => funext fun t => funext fun c => funext fun i => funext (correct n t c i)
      unfold resize
      rw [e]
    exact common A R (same.symm ▸ a)
  · intro full base A R uniform
    exact full (resize A R L) R uniform (fun _ _ _ _ _ => rfl)

/-- Scalar average over all legal lengths, including zero. This is a
mathematical average. It does not supply a circuit to sample a length. -/
noncomputable def lengthMean (L : ℕ → ℕ) (w : ℕ → ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (↑(L n+1) : ℝ≥0∞)⁻¹ * ∑ i : Fin (L n+1), w n i.val

/-- Nonnegative entries prevent cancellation. A polynomial number of
choices is sufficient for the converse, without generating L. -/
theorem envelope_iff_mean (poly : WordAlgorithmGrowth.Poly id L) :
    Envelope L w ↔ Negligible (lengthMean L w) := by
  constructor
  · rintro ⟨η, small, bound⟩
    apply negligible_of_eventual_upper_bound small
    apply Eventually.of_forall
    intro n
    have nz : (↑(L n+1) : ℝ≥0∞) ≠ 0 := by positivity
    calc
      lengthMean L w n ≤ (↑(L n+1) : ℝ≥0∞)⁻¹ * ∑ _ : Fin (L n+1), η n :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => bound n _ (Nat.le_of_lt_succ i.isLt)) zero_le
      _ = η n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel nz (ENNReal.natCast_ne_top _), one_mul]
  · intro small
    have row : Negligible (fun n => (↑(L n+1) : ℝ≥0∞) * lengthMean L w n) := by
      obtain ⟨C, k, bound⟩ := poly.add (WordAlgorithmGrowth.const id 1)
      apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul small (k+1))
      filter_upwards [eventually_ge_atTop C] with n le
      have size : L n+1 ≤ (n+1)^(k+1) := by
        rw [pow_succ']
        exact (bound n).trans (Nat.mul_le_mul_right _ (le.trans (Nat.le_succ _)))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
    refine ⟨_, row, fun n l le => ?_⟩
    have nz : (↑(L n+1) : ℝ≥0∞) ≠ 0 := by positivity
    rw [lengthMean, ← mul_assoc, ENNReal.mul_inv_cancel nz (ENNReal.natCast_ne_top _), one_mul]
    let i : Fin (L n+1) := ⟨l, Nat.lt_succ_of_le le⟩
    exact Finset.single_le_sum (fun j _ => show 0 ≤ w n j.val from zero_le) (Finset.mem_univ i)

theorem envelope_iff_squared :
    Envelope L w ↔ Envelope L (fun n l => (w n l)^2) := by
  rw [envelope_iff_eventually, envelope_iff_eventually]
  constructor
  · intro h k
    filter_upwards [h 0, h k] with n unit small
    intro l le
    have u : w n l ≤ 1 := by simpa using (unit l le).le
    rw [pow_two]
    exact (mul_le_of_le_one_right zero_le u).trans_lt (small l le)
  · intro h k
    filter_upwards [h (k*2)] with n small
    intro l le
    apply lt_of_not_ge
    intro big
    have low := small l le
    rw [pow_mul] at low
    exact low.not_ge (pow_le_pow_left₀ zero_le big 2)

/-- For polynomial envelopes one can equivalently ask for a negligible
mean square of the individual gaps. Squaring precedes the averaging.
This reformulation does not claim that this mean is itself a game gap. -/
theorem binding_iff_mean_square (poly : WordAlgorithmGrowth.Poly id L) :
    (∀ m : ℕ → ℕ, (∀ n, m n ≤ L n) → Binding P m) ↔
      ∀ {base : ℕ → ℕ} (A : Sender base) (R : Response A),
        Uniform (resize A R L) →
        Negligible (lengthMean L (fun n l => (advantageAt P A R n l)^2)) := by
  rw [binding_iff_envelope]
  constructor
  · intro common base A R uniform
    exact (envelope_iff_mean poly).mp (envelope_iff_squared.mp (common A R uniform))
  · intro mean base A R uniform
    exact envelope_iff_squared.mpr ((envelope_iff_mean poly).mpr (mean A R uniform))

end OwfCommit.LengthBridge
