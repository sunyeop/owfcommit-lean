import OwfCommit.Circuits.MeasuredPrograms.Endpoint

/-! From measured output probabilities to the pullback of an arbitrary acceptance test. -/
namespace OwfCommit.MeasuredProgramEvents

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical
open MeasuredProgramPlan (Plan eval)
open MeasuredProgramSpec (Family Specification Compiled average)
open UniformInverter (QuantumCode inputWord)
open PooledInverterSynthesis (Polynomial)
open NormalizationBasis (layout)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β : Type} {d k : ℕ} (P : Plan α d k)

theorem eval_zero (t : ℕ) (h : List (Bits k)) :
    eval P t h (fun _ => 0) = 0 := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [eval]
    cases P.word h <;> simp only [ih,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]

theorem eval_sum [Fintype β] (t : ℕ) (h : List (Bits k)) (E : β → α → Operator d) :
    eval P t h (fun a => ∑ b, E b a) = ∑ b, eval P t h (E b) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [eval]
    cases P.word h with
    | none => exact ih _
    | some W =>
      simp only [ih,Matrix.mul_sum,Matrix.sum_mul]
      rw [Finset.sum_comm]

def test (f : α → Bool) (x : α) : Operator d := if f x then 1 else 0

theorem event [Fintype α] (t : ℕ) (j : Fin d) (f : α → Bool) :
    (eval P t [] (test f) j j).re =
      ∑ y, if f y then MeasuredProgramPlan.probability P t y j else 0 := by
  let E : α → α → Operator d := fun b a => if a = b then test f b else 0
  have e : (test f : α → Operator d) = fun a => ∑ b, E b a := by
    funext a
    simp [E]
  rw [e,eval_sum,Matrix.sum_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases h : f a <;>
    simp only [E,test,h,Bool.false_eq_true,ite_false,ite_true,ite_self,eval_zero,Matrix.zero_apply,
      Complex.zero_re,MeasuredProgramPlan.probability]

theorem mapped [Fintype α] (μ : PMF α) (f : α → Bool) :
    ((μ.map f) true).toReal = ∑ y, if f y then (μ y).toReal else 0 := by
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    cases h : f i <;> simp
  · intro i _
    split
    · exact μ.apply_ne_top i
    · simp

def score {c : ℕ} [NeZero d] (T : Bits c → Plan α d k) (t : ℕ) (f : α → Bool) :=
  ((2 : ℝ)^c)⁻¹ * ∑ b, (eval (T b) t [] (test f) 0 0).re

theorem law [Fintype α] {c : ℕ} [NeZero d] (T : Bits c → Plan α d k) (t : ℕ) (μ : PMF α)
    (eq : ∀ y, (μ y).toReal = ((2 : ℝ)^c)⁻¹ * ∑ b, MeasuredProgramPlan.probability (T b) t y 0)
    (f : α → Bool) : ((μ.map f) true).toReal = score T t f := by
  simp only [mapped,score,event,eq]
  conv_rhs => rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases h : f y <;> simp

end

end OwfCommit.MeasuredProgramEvents
