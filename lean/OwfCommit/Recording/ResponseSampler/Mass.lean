import OwfCommit.Recording.ResponseSampler.Link
import OwfCommit.Circuits.EffectBounds.Challenge

/-! Extract every positive report mass by preparing the same initial state and testing a singleton. -/
namespace OwfCommit.ResponseSamplerMass

open ClassicalInteraction Matrix FiniteGateSet MeasuredProgramPlan
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open HeavyParentInstrument EffectBound ResponseSamplerLocal

open ProverInstruments
open CHVJointOracle (labels)
open ResponseSamplerLink (Relation Final)
open ResponseSamplerEmbed (route)
open scoped ComplexOrder MatrixOrder

variable {X : Type} {d D p k t s : ℕ}

def padTo (P : Plan X D k) (t : ℕ) := bind P t (fun x => constant x)

theorem eval_pad {P : Plan X D k} (h : t ≤ s) (E : X → Operator D) :
    eval (padTo P t) s [] E = eval P t [] E := by
  conv_lhs => rw [← Nat.add_sub_of_le h]
  rw [padTo,eval_bind]
  simp

theorem bounded_pad {P : Plan X D k} (h : t ≤ s) (a : Bounded P t) :
    Bounded (padTo P t) s := by
  rw [← Nat.add_sub_of_le h]
  exact bounded_bind _ _ _ a fun x => bounded_constant (s-t) x

def Starts (R : Relation d (2^p)) (ρ : State d) (P : Plan Unit (2^p) k) (s : ℕ) : Prop :=
  ∀ A B, R A B → (A * ρ.density).trace.re =
    (eval P s [] (fun _ => B) 0 0).re

theorem singleton [DecidableEq X] (μ : PMF X) (y : X) :
    (μ.map (fun x => decide (x = y))) true = μ y := by
  rw [PMF.map_apply,tsum_eq_single y]
  · simp
  · intro x hx
    simp [hx]

theorem point {R : Relation d (2^p)} {ρ : State d} {P : Plan Unit (2^p) k}
    {Q : Plan (Option X) (2^p) k} {W : Program (Option X) d}
    (seed : Starts R ρ P s) (law : Final R Q t W) (x : X) :
    (((W.run ρ).map Prod.fst) (some x)).toReal =
      MeasuredProgramPlan.probability (bind P s (fun _ => Q)) (s+t) (some x) 0 := by
  let test := fun y : Option X => decide (y = some x)
  have pair := seed _ _ (law test (by simp [test]))
  change (labels W ρ (some x)).toReal = _
  rw [← singleton,labels_score,MeasuredProgramPlan.probability,eval_bind]
  refine pair.trans ?_
  refine congrArg (fun E : Option X → Operator (2^p) =>
    (eval P s [] (fun _ => eval Q t [] E) 0 0).re) ?_
  funext y
  by_cases h : y = some x <;> simp [test,h]

theorem none_point {t : ℕ} (x : X) :
    MeasuredProgramPlan.probability (constant (k := k) (d := 2^p) none) t (some x) 0 = 0 := by
  simp [MeasuredProgramPlan.probability]

end
end OwfCommit.ResponseSamplerMass
