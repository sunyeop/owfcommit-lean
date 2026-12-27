import OwfCommit.Hashing.TargetReduction.Tape
import OwfCommit.Hashing.TargetReduction.Thin

/-! The loss from all public positions is polynomial, while the additive compression error decays exponentially. Fix the accuracy exponent and the inversion exponent before choosing the single response program. -/
namespace OwfCommit.TargetReductionScale

open Filter TargetReductionTape
open TargetReductionPacket (depth cost)
open TargetReductionWidths (depthCode caseCode)
open TargetReductionLinear (rate)
open PendingSelection (padded)
open LengthPreservingHashEndpoint (Instance)
open WordAlgorithmGrowth (Poly const)
open HonestImplementationWidth (polynomial)
open PublicModelAsymptotic (inverse_pos eventually_toReal_lt scale_inverse)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance)

def factor (n : ℕ) : ℕ := 6 * depth (L.v n) n + 2 * padded (positions L n)

theorem polynomial_factor : Poly id (factor L) := by
  have D : Poly id (fun n => depth (L.v n) n) := polynomial (depthCode L.program)
  have C : Poly id (positions L) := polynomial (caseCode L.program)
  have P : Poly id (fun n => padded (positions L n)) :=
    ((const _ 2).mul C).mono (fun n => ShiftedTargetHash.paddedSize_le_twice (positive L n))
  exact ((const _ 6).mul D).add ((const _ 2).mul P)

theorem factor_power :
    ∃ l : ℕ, ∀ᶠ n in atTop, (factor L n : ℝ) ≤ (↑(n+1) : ℝ)^l := by
  obtain ⟨c,d,h⟩ := polynomial_factor L
  refine ⟨d+1,?_⟩
  filter_upwards [eventually_ge_atTop c] with n hn
  have e : factor L n ≤ (n+1)^(d+1) := by
    rw [pow_succ,mul_comm]
    exact (h n).trans (Nat.mul_le_mul_right _ (show c ≤ n+1 by omega))
  exact_mod_cast e

theorem tiny (j : ℕ) : ∀ᶠ n in atTop, rate (n+1) ≤ inversePower n j := by
  have h := SequentialSoundness.half_pow_negligible_linear (rounds := fun n => n+1)
    (Eventually.of_forall Nat.le_succ)
  filter_upwards [eventually_toReal_lt h j] with n hn
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 : ℝ)/2^(n+1)),
    div_pow,one_pow,rate] using hn.le

theorem strict {n : ℕ} (hn : 0 < n) (k : ℕ) :
    inversePower n (k+1) < inversePower n k := by
  have h : (1:ℝ) < ↑(n+1) := by exact_mod_cast (show 1 < n+1 by omega)
  rw [inversePower,pow_succ]
  exact mul_lt_of_lt_one_right (inverse_pos n k) (inv_lt_one_of_one_lt₀ h)

theorem small (k : ℕ) :
    ∃ j : ℕ, ∀ᶠ n in atTop, ∀ s : ℝ, s ≤ inversePower n j →
      cost (L.v n) n + (padded (positions L n) : ℝ) * (s + inversePower n j) <
      inversePower n k := by
  obtain ⟨l,hle⟩ := factor_power L
  let j := k+1+l
  refine ⟨j,?_⟩
  filter_upwards [hle,tiny j,eventually_gt_atTop 0] with n h t hn
  intro s hs
  calc
    _ ≤ (depth (L.v n) n : ℝ) * (6 * inversePower n j) +
        (padded (positions L n) : ℝ) * (inversePower n j + inversePower n j) := by
          unfold cost
          gcongr
    _ = (factor L n : ℝ) * inversePower n j := by
          unfold factor
          push_cast
          ring
    _ ≤ inversePower n (k+1) := scale_inverse (by positivity) h le_rfl
    _ < inversePower n k := strict hn k

open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

theorem real_lower {p : ℝ≥0∞} (finite : p ≠ ⊤) (n j : ℕ) :
    (↑(n+1) : ℝ≥0∞)⁻¹ ^ j ≤ p ↔ inversePower n j ≤ p.toReal := by
  rw [← OwfCommit.ofReal_inversePower,← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top finite,
    ENNReal.toReal_ofReal (inverse_pos n j).le]

end
end OwfCommit.TargetReductionScale
