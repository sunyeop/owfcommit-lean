import OwfCommit.Recording.Construction.Support
import OwfCommit.Recording.ResponseSampler.Subset
import OwfCommit.Circuits.MeasuredPrograms.Events

/-! An absent event with zero diagonal weight has zero Kraus columns there. Hence changing the reward on those labels leaves all the corresponding columns unchanged. -/
namespace OwfCommit.RecorderConstructionSilence

open ClassicalInteraction Matrix
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan Bounded eval)
open ResponseSamplerLocal (bind constant eval_bind eval_constant)
open ResponseSamplerLink (Relation Live Final)
open ResponseSamplerEmbed (Realizes Reads pull_constant)
open EffectBound (pull pull_continueWith)
open scoped Classical
open RecorderConstructionSupport (Output eval_congr)
open ResponseSamplerSubset (Tracks)
open MeasuredProgramEvents (eval_zero)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d D k t : ℕ} {X : Type}

def mark (bad : X → Prop) (x : X) : Operator d := if bad x then 1 else 0

theorem weight (K : Operator d) (i : Fin d) :
    ((Kᴴ * K) i i).re = ∑ u, ‖K u i‖^2 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem paid (W : Program X d) (bad : X → Prop) (i : Fin d) :
    (pull W (mark bad) i i).re =
      ∑ a : W.Path, ∑ j, if bad (W.report a) then
        ∑ u, ‖W.instrument.kraus a j u i‖^2 else 0 := by
  simp only [pull,Matrix.sum_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : bad (W.report a)
  · simp only [mark,ite_eq_left h,Matrix.mul_one,weight]
  · simp [mark,h]

theorem vanish {Y : Type} [Fintype Y] {f : Y → ℝ}
    (zero : ∑ a, f a = 0) (pos : ∀ a, 0 ≤ f a) (y : Y) : f y = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun a _ => pos a).mp zero y (Finset.mem_univ y)

theorem silent (W : Program X d) (bad : X → Prop) (i : Fin d)
    (zero : pull W (mark bad) i i = 0) (a : W.Path) (h : bad (W.report a)) :
    ∀ j u, W.instrument.kraus a j u i = 0 := by
  have z := congrArg Complex.re zero
  rw [paid,Complex.zero_re] at z
  have t := vanish z (fun a => Finset.sum_nonneg fun j _ => by
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl) a
  simp only [ite_eq_left h] at t
  intro j u
  have one := vanish t (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) j
  have sq := vanish one (fun _ => sq_nonneg _) u
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp sq)

theorem same_column (W : Program X d) (bad : X → Prop) (i j : Fin d)
    (zero : pull W (mark bad) j j = 0)
    {E F : X → Operator d} (agree : ∀ x, ¬ bad x → E x = F x) :
    pull W E i j = pull W F i j := by
  simp only [pull,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : bad (W.report a)
  · have gone := silent W bad j zero a h b
    simp only [Matrix.mul_apply,gone,mul_zero,Finset.sum_const_zero]
  · rw [agree _ h]

end

end OwfCommit.RecorderConstructionSilence
