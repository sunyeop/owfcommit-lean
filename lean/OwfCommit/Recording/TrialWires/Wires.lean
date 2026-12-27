import OwfCommit.Recording.TrialWires.Gate
import OwfCommit.Circuits.Wiring.Insert

/-! A local word may run while an earlier coherent slot remains live.
No restriction is placed on the state of the spectator slot. -/
namespace OwfCommit.TrialWireWires

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open HeavyWorkspaceSender (Layout)
open CircuitWiring (rename)
open ProverResponseLaw (insert)
open scoped Classical
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d w q n : ℕ} (L : Layout d w)
  (s : Fin d ↪ Fin (2^q)) (b : Fin L.dim ↪ Fin (2^n)) (wire : Fin q ↪ Fin n)

structure Places : Prop where
  inside : ∀ i t, ((basis n).symm (b (L.coordinates.symm (i,t)))) ∘ wire = (basis q).symm (s i)
  outside : ∀ i j t y, y ∉ Set.range wire →
    (basis n).symm (b (L.coordinates.symm (i,t))) y =
      (basis n).symm (b (L.coordinates.symm (j,t))) y

theorem extended (placed : Places L s b wire) (W : Word q) (U : Operator d)
    (act : run W * insert s = insert s * U) :
    run (rename wire W) * insert b = insert b * L.extend L U := by
  ext i j : 1
  obtain ⟨⟨a,t⟩,rfl⟩ := L.coordinates.symm.surjective j
  obtain ⟨y,rfl⟩ := (basis n).surjective i
  let addr (x : Fin d) := b (L.coordinates.symm (x,t))
  let z := fun x => (basis n).symm (addr x)
  have sub (x : Fin d) : z x ∘ wire = (basis q).symm (s x) := placed.inside x t
  have rest (x : Fin d) (l : Fin n) (out : l ∉ Set.range wire) :
      z x l = z a l := placed.outside x a t l out
  have same (x : Fin d) (con : ∀ l, l ∉ Set.range wire → y l = z a l) :
      basis n y = addr x ↔ basis q (y ∘ wire) = s x := by
    have h : basis n (z x) = addr x := Equiv.apply_symm_apply ..
    have h' : basis q (z x ∘ wire) = s x := by rw [sub,Equiv.apply_symm_apply]
    rw [← h,← h',(basis _).injective.eq_iff,(basis _).injective.eq_iff]
    constructor
    · rintro rfl; rfl
    · intro hxy
      funext l
      by_cases hl : l ∈ Set.range wire
      · obtain ⟨r,rfl⟩ := hl
        exact congrFun hxy r
      exact (con l hl).trans (rest x l hl).symm
  have hs := congrArg (fun m => m (basis q (y ∘ wire)) a) act
  simp only [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  have left :
      (run (rename wire W) * insert b) (basis n y) (L.coordinates.symm (a,t)) =
        if ∀ l, l ∉ Set.range wire → y l = z a l then run W (basis q (y ∘ wire)) (s a)
        else 0 := by
    have eq : b (L.coordinates.symm (a,t)) = basis n (z a) := (Equiv.apply_symm_apply ..).symm
    rw [Matrix.mul_apply]
    simp only [ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [eq,CircuitWiring.run_rename,sub,Equiv.apply_symm_apply]
  rw [left,Matrix.mul_apply,← L.coordinates.symm.sum_comp,Fintype.sum_prod_type]
  simp only [Layout.extend_entry,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split
  next con =>
    simp only [ProverResponseLaw.insert]
    exact hs.trans (Finset.sum_congr rfl fun x _ => by
      change _ = (if basis n y = addr x then 1 else 0) * _
      simp only [same x con])
  next con =>
    symm
    apply Finset.sum_eq_zero
    intro x _
    have neq : basis n y ≠ addr x := by
      intro eq
      have hxy : y = z x := (basis n).injective (eq.trans (Equiv.apply_symm_apply ..).symm)
      exact con (fun l hl => (congrFun hxy l).trans (rest x l hl))
    change (if basis n y = addr x then 1 else 0) * _ = _
    rw [ite_eq_right neq,zero_mul]

def lift (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix.unitaryGroup (Fin L.dim) ℂ :=
  ⟨L.extend L (U : Operator d), Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose,Layout.extend_adj,← Layout.extend_mul,
      show (U : Operator d)ᴴ * U = 1 from Unitary.coe_star_mul_self U,Layout.extend_one])⟩

def under (w : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix.unitaryGroup (Fin (d*w)) ℂ :=
  lift (Layout.product d w) U

theorem on_blank {X : Type} [Fintype X] (J : Instrument X d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (under (InstrumentDilation.workspace J) U).val * TrialDilation.init J =
      TrialDilation.init J * (U : Operator d) := by
  ext x j : 1
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective x
  let A := Layout.product d (InstrumentDilation.workspace J)
  have h : (under (InstrumentDilation.workspace J) U).val (finProdFinEquiv (i,t))
      (finProdFinEquiv (j,InstrumentDilation.blank J)) =
      if t = InstrumentDilation.blank J then (U : Operator d) i j else 0 :=
    A.extend_entry A _ _ _ _ _
  simp only [Matrix.mul_apply,TrialDilation.init,InstrumentDilation.zeroEmbedding,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [h]
  by_cases e : t = InstrumentDilation.blank J <;> simp [e,ite_mul]

end
end OwfCommit.TrialWireWires
