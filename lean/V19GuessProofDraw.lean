import V19GuessProofMix

/-! Splitting independent fair strings and the fair abort branch. -/
namespace OwfCommit.V19GuessProofDraw

open ClassicalInteraction Matrix V19FiniteGateSet
open V19FlowProofPlan (Plan eval Bounded detect)
open V19PathProofSpec (Realization)
open V19PathProofColumns (Path index amplitude success success_eq)
open V19PathProofTree (traces)
open V19FlowProofPaths (pathValue)
open V19PhysicalReadout (Dilation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open V19GuessProofPaths (yes effect)
open V19GuessProofMix (split coin)
open V19ResponderProofLocal (constant eval_constant)
variable {d k v w n : ℕ}

theorem fair : effect (fun z : Bits (w+1) => (constant (z 0) : Plan Bool d k)) n =
    (1/2:ℝ) • (1 : Operator d) := by
  rw [effect,split]
  simp only [eval_constant,coin,Equiv.coe_fn_mk,Fin.cons_zero,yes,ite_true,
    Bool.false_eq_true,ite_false,add_zero,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  simp [Bits,one_div]

def combine {α : Type} (Q : Bits v → Bits w → α) (z : Bits (v+w)) : α :=
  let x := (Fin.appendEquiv v w).symm z
  Q x.1 x.2

theorem value (Q : Bits v → Bits w → Plan Bool d k) (n : ℕ) :
    effect (combine Q) n = ((2:ℝ)^v)⁻¹ • ∑ z, effect (Q z) n := by
  unfold effect
  rw [← Equiv.sum_comp (Fin.appendEquiv v w), Fintype.sum_prod_type]
  simp only [combine,Equiv.symm_apply_apply]
  rw [← Finset.smul_sum,smul_smul,pow_add,mul_inv]

end
end OwfCommit.V19GuessProofDraw
