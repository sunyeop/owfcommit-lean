import OwfCommit.Quantum.ReflectionBound
import OwfCommit.Commitment.GapAsymptotics
import OwfCommit.Commitment.ExponentialHiding
import OwfCommit.Commitment.HidingBound
import OwfCommit.Model.CommitmentGames
import Mathlib.Tactic.FieldSimp

/-!
# Soundness for a single fair challenge

The square of the prover's advantage over one half is bounded by the probability that two
successive acceptance tests both pass. An edge experiment bounds that probability using the
gap of a single bit sender.
-/
namespace OwfCommit.ChallengeSoundness

open Filter
open scoped InnerProductSpace ENNReal

noncomputable section

/-- The two public acceptance tests conjugated by the prover's response
    unitaries. The state can contain the generated graph and its purification. -/
structure Tests where
  dim : ℕ
  ψ : OpeningSpace dim
  unit : ‖ψ‖ = 1
  test : Bool → Submodule ℂ (OpeningSpace dim)

def Tests.accept (T : Tests) (b : Bool) : ℝ := ‖(T.test b).starProjection T.ψ‖ ^ 2
def Tests.fair (T : Tests) : ℝ := (T.accept false + T.accept true) / 2
def Tests.joint (T : Tests) : ℝ :=
  ‖(T.test true).starProjection ((T.test false).starProjection T.ψ)‖ ^ 2

/-- A projective test for challenge zero can be followed by the test for
    challenge one on the same state. Positive excess over one half gives a
    quadratic lower bound on the probability of passing both. -/
theorem Tests.excess_sq_le_joint (T : Tests) : (max (T.fair - 1/2) 0)^2 ≤ T.joint := by
  let P := T.test false
  let Q := T.test true
  let u := P.starProjection T.ψ
  let v := Pᗮ.starProjection T.ψ
  have huv : u + v = T.ψ := P.starProjection_add_starProjection_orthogonal _
  have hpy : (1 : ℝ) = ‖u‖^2 + ‖v‖^2 := by
    simpa only [T.unit, one_pow] using P.norm_sq_eq_add_norm_sq_starProjection T.ψ
  have htri : ‖Q.starProjection T.ψ‖ ≤ ‖Q.starProjection u‖ + ‖v‖ := by
    calc
      _ = ‖Q.starProjection u + Q.starProjection v‖ := by rw [← map_add, huv]
      _ ≤ ‖Q.starProjection u‖ + ‖Q.starProjection v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (Q.norm_starProjection_apply_le v)
  have hQ : ‖Q.starProjection T.ψ‖ ≤ 1 := (Q.norm_starProjection_apply_le T.ψ).trans_eq T.unit
  have hv : ‖v‖ ≤ 1 := (Pᗮ.norm_starProjection_apply_le T.ψ).trans_eq T.unit
  have hsub : (‖Q.starProjection T.ψ‖ - ‖v‖) * (‖Q.starProjection T.ψ‖ + ‖v‖) ≤
      ‖Q.starProjection u‖ * 2 :=
    mul_le_mul (sub_le_iff_le_add.mpr htri) (by linarith only [hQ, hv]) (by positivity)
      (norm_nonneg _)
  have hc : T.fair - 1/2 ≤ ‖Q.starProjection u‖ := by
    change (‖u‖^2 + ‖Q.starProjection T.ψ‖^2)/2 - 1/2 ≤ _
    nlinarith only [hpy, hsub]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le hc (norm_nonneg _)) 2

/-- Born weights of the control-plus outcome, written after applying the
    common unitary to both arms. The input arm was a valid opening to the
    first bit. In the measured experiment the two bit outcomes are added as
    probabilities and all witnesses for each bit remain coherent. -/
def controlPlus {d : ℕ} (V W : Submodule ℂ (OpeningSpace d)) (y : OpeningSpace d)
    (measureBit : Bool) : ℝ :=
  let u := V.starProjection y
  let v := W.starProjection y
  if measureBit then (‖y + u‖^2 + ‖v‖^2) / 4
  else ‖(y + u) + v‖^2 / 4

theorem controlPlus_gap {d : ℕ} (V W : Submodule ℂ (OpeningSpace d)) (h : W ≤ Vᗮ)
    (y : OpeningSpace d) :
    controlPlus V W y false - controlPlus V W y true = ‖W.starProjection y‖^2 / 2 := by
  have huv : ⟪V.starProjection y, W.starProjection y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (h (W.starProjection_apply_mem y)) _ (V.starProjection_apply_mem y)
  have hv : RCLike.re ⟪y, W.starProjection y⟫_ℂ = ‖W.starProjection y‖^2 := by
    rw [inner_re_symm (𝕜 := ℂ)]
    exact W.re_inner_starProjection_eq_normSq y
  simp only [controlPlus, Bool.false_eq_true, ↓reduceIte]
  rw [norm_add_sq (𝕜 := ℂ) (y + V.starProjection y), inner_add_left, huv, add_zero, hv]
  ring

/-- Each entry corresponds to one padded uniformly sampled edge. The
    two arrays of signed differences are the measured effects of the two
    attack branches. Their operational realization is an explicit input. -/
structure EdgeExperiment (T : Tests) (M : ℕ) (d : ℝ) where
  pos : 0 < M
  hybrid : ℕ → ℝ
  first : hybrid 0 = T.joint
  last_nonneg : 0 ≤ hybrid M
  transition : Fin M → ℝ
  coverage : hybrid M ≤ ∑ i, transition i
  branches : d = (1/4) * ((∑ i : Fin M, (hybrid i - hybrid (i.val+1))) / M) +
    (3/4) * ((∑ i : Fin M, transition i / 2) / M)

private theorem telescope (q : ℕ → ℝ) (M : ℕ) :
    (∑ i : Fin M, (q i - q (i.val+1))) = q 0 - q M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, ← sub_add_sub_cancel (q 0) (q m) (q (m+1))]
    simp [ih]

theorem EdgeExperiment.bound {T M d} (E : EdgeExperiment T M d) :
    (max (T.fair - 1/2) 0)^2 ≤ 4 * M * |d| := by
  have hp : (0 : ℝ) < M := by exact_mod_cast E.pos
  have hb := E.branches
  rw [telescope, E.first, ← Finset.sum_div] at hb
  field_simp at hb
  have hq : T.joint ≤ 4 * M * d := by nlinarith only [hb, E.coverage, E.last_nonneg]
  exact T.excess_sq_le_joint.trans (hq.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

theorem negligible_of_square {p : ℕ → ℝ≥0∞} (hp : Negligible (fun n => (p n)^2)) :
    Negligible p := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [negligible_iff_eventually_lt_inv_pow.mp hp (k*2)] with n hn
  rw [pow_mul] at hn
  by_contra! h
  exact hn.not_ge (pow_le_pow_left' h 2)

/-- Transfers collapse-binding of a single uniform attacker across lengths
    to the excess acceptance probability of one fair graph challenge. -/
theorem oneRound_excess_negligible {E : ExecutionModel} {P : BitProtocol}
    (binding : CollapseBinding E P) (T : ℕ → Tests) (M : ℕ → ℕ)
    (hM : ∃ k : ℕ, ∀ᶠ n in atTop, M n ≤ (n+1)^k)
    (attack : E.Attack)
    (run : ∀ᶠ n in atTop, Nonempty (EdgeExperiment (T n) (M n)
      ((E.openingTest P attack n).signedGap P n))) :
    Negligible (fun n => ENNReal.ofReal ((T n).fair - 1/2)) := by
  obtain ⟨k,hpoly⟩ := hM
  have h4 : Negligible (fun n => 4 * ENNReal.ofReal |(E.openingTest P attack n).signedGap P n|) := by
    have h := binding attack
    refine ((h.add h).add (h.add h)).congr fun n => ?_
    simp only [Pi.add_apply]
    ring
  apply negligible_of_square
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul h4 k)
  filter_upwards [hpoly,run] with n hn he
  obtain ⟨w⟩ := he
  have h := ENNReal.ofReal_le_ofReal w.bound
  rw [ENNReal.ofReal_pow (le_max_right _ _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast] at h
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] at h
  have hcast : (M n : ℝ≥0∞) ≤ (↑(n+1) : ℝ≥0∞)^k := by exact_mod_cast hn
  calc
    _ ≤ _ := h
    _ = (M n : ℝ≥0∞) * (4 * ENNReal.ofReal |(E.openingTest P attack n).signedGap P n|) := by
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcast zero_le

end
end OwfCommit.ChallengeSoundness
