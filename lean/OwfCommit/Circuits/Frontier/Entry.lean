import OwfCommit.Circuits.Frontier.Gate

/-!
# An entrywise comparison with the upstream gate evaluator

The single-gate proof calls the CSLib Frontier ket-action theorems.
The computational-basis index in this library is a finite number,
while the upstream register is indexed by bit strings.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (GateCode PlacedGate ket)
open FiniteGateSet (Local basis hMatrix invSqrtTwo h_entry x_entry cnot_entry toffoli_entry)
open Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {q : ℕ} {p : PlacedGate q}

theorem classical_entry {t : ℕ} {cs : List ℕ}
    (hp : GateCode.toPlacedGate? q ⟨false,t,cs⟩ = some p) (ht : t < q)
    (y x : Bits q) :
    p.matrix.val y x = if y = Function.update x ⟨t,ht⟩
      (x ⟨t,ht⟩ ^^ cs.all fun c => (List.ofFn x).getD c false) then 1 else 0 := by
  rw [← p.eval_ket_apply,GateCode.eval_toPlacedGate_ket hp ht,Cslib.Quantum.ket_apply]

private theorem update_iff (i : Fin q) (x y : Bits q) (b : Bool) :
    y = Function.update x i b ↔
      y i = b ∧ (∀ j : {j : Fin q // j ≠ i}, y j.val = x j.val) := by
  constructor
  · intro e
    subst y
    exact ⟨Function.update_self ..,fun j => Function.update_of_ne j.property ..⟩
  · rintro ⟨eq,rest⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp [eq]
    · rw [Function.update_of_ne hj]
      exact rest ⟨j,hj⟩

theorem hadamard_entry (i : Fin q)
    (hp : GateCode.toPlacedGate? q ⟨true,i.val,[]⟩ = some p) (y x : Bits q) :
    p.matrix.val y x = (Local.denote (.h i)).val (basis q y) (basis q x) := by
  change _ = (FiniteGateSet.hadamard i).val _ _
  rw [← p.eval_ket_apply,GateCode.eval_toPlacedGate_hadamard_ket hp i.isLt,
    h_entry,Fintype.sum_bool]
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,
    Cslib.Quantum.ket_apply,smul_eq_mul,update_iff]
  by_cases same : ∀ j : {j : Fin q // j ≠ i}, y j.val = x j.val
  · simp only [iff_true_intro same,and_true,ite_true]
    cases x i <;> cases y i <;> simp [hMatrix,invSqrtTwo]
  · simp only [iff_false_intro same,and_false,ite_false,mul_zero,add_zero]

theorem entry (g : Local q) (c : GateCode)
    (hg : lower q c = some g) (hp : GateCode.toPlacedGate? q c = some p) (y x : Bits q) :
    p.matrix.val y x = g.denote.val (basis q y) (basis q x) := by
  have e := (lower_iff c g).mp hg
  cases g with
  | t i => cases e
  | h i =>
    cases e
    exact hadamard_entry i hp y x
  | x i =>
    cases e
    rw [classical_entry hp i.isLt,x_entry]
    simp
  | cnot i j ne =>
    cases e
    rw [classical_entry hp j.isLt,cnot_entry]
    simp [List.getD_eq_getElem?_getD,i.isLt]
  | toffoli i j k a b d =>
    cases e
    rw [classical_entry hp k.isLt,toffoli_entry]
    simp [List.getD_eq_getElem?_getD,i.isLt,j.isLt]

end
end OwfCommit.FrontierCircuit
