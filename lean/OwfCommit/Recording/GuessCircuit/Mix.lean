import OwfCommit.Recording.GuessCircuit.Linear

/-! An independent fair challenge and the deterministic receiver-tape maps with their exact finite averages. -/
namespace OwfCommit.GuessCircuitMix

open ClassicalInteraction Matrix FiniteGateSet
open MeasuredProgramPlan (Plan eval Bounded detect)
open SimulationBranchSpec (Realization)
open SimulationBranchColumns (Path index amplitude success success_eq)
open SimulationBranchTree (traces)
open MeasuredProgramPaths (pathValue)
open PhysicalReadout (Dilation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open GuessCircuitPaths (yes effect)
open scoped ENNReal

variable {d k c n : ℕ}

def coin : Bool × Bits c ≃ Bits (c+1) where
  toFun z := Fin.cons z.1 z.2
  invFun y := ⟨y 0, Fin.tail y⟩
  left_inv := by rintro ⟨b,z⟩; simp
  right_inv := Fin.cons_self_tail

theorem split (E : Bits (c+1) → Operator d) :
    ((2:ℝ)^(c+1))⁻¹ • ∑ i, E i =
    ((2:ℝ)^c)⁻¹ • ∑ i : Bits c,
      (2:ℝ)⁻¹ • (E (coin (true,i)) + E (coin (false,i))) := by
  rw [← Equiv.sum_comp coin E, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib,← Finset.smul_sum,smul_smul,pow_succ,mul_inv]

theorem push {X Y : Type} [Fintype X] [Fintype Y]
    (μ : PMF X) (tape : X → Y) (E : Y → Operator d) :
    (∑ y, ((μ.map tape) y).toReal • E y) = ∑ x, (μ x).toReal • E (tape x) := by
  have h (y : Y) : ((μ.map tape) y).toReal • E y =
      ∑ x, if tape x = y then (μ x).toReal • E y else 0 := by
    rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum,Finset.sum_smul]
    · apply Finset.sum_congr rfl
      intro x _
      by_cases e : tape x = y <;> simp [e,Ne.symm]
    · intro x _
      split <;> simp [μ.apply_ne_top]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem uniform {Y : Type} [Fintype Y] (tape : Bits c → Y) (E : Y → Operator d) :
    ((2:ℝ)^c)⁻¹ • ∑ z, E (tape z) =
      ∑ y, (((PMF.uniformOfFintype (Bits c)).map tape) y).toReal • E y := by
  rw [push,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [PMF.uniformOfFintype_apply,Bits]

def challenge (Q : Bits c → Bool → Plan Bool d k) (z : Bits (c+1)) : Plan Bool d k :=
  let b := z 0
  let P := Q (Fin.tail z) b
  if b then ResponseSamplerLocal.map P (!·) else P

theorem challenge_bound (Q : Bits c → Bool → Plan Bool d k)
    (H : ∀ z b, Bounded (Q z b) n) (z : Bits (c+1)) : Bounded (challenge Q z) n := by
  unfold challenge
  dsimp only
  split
  · exact ResponseSamplerLocal.bounded_map _ _ _ (H _ _)
  · exact H _ _

theorem challenge_value (Q : Bits c → Bool → Plan Bool d k) (n : ℕ) :
    effect (challenge Q) n = ((2:ℝ)^c)⁻¹ • ∑ z,
      (2:ℝ)⁻¹ • (1 + eval (Q z false) n [] yes - eval (Q z true) n [] yes) := by
  rw [effect,split]
  apply congrArg (fun B : Operator d => ((2:ℝ)^c)⁻¹ • B)
  apply Finset.sum_congr rfl
  intro i _
  simp only [challenge,coin,Equiv.coe_fn_mk,Fin.cons_zero,Fin.tail_cons,
    Bool.false_eq_true,ite_true,ite_false,GuessCircuitLinear.flip]
  rw [sub_add_eq_add_sub]

end
end OwfCommit.GuessCircuitMix
