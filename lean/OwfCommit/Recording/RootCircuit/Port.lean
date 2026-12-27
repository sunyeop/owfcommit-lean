import OwfCommit.Recording.RootCircuit.Fine
import OwfCommit.Circuits.Wiring.Basic

/-! Put the two clean high wires of the controller after its record,
so the data register is a prefix and the history label is a suffix. -/
namespace OwfCommit.RootCircuitPort

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open CircuitWiring (rename run_rename)
open CoherentSimulationPad (port zeros port_basis memory)
open SimulationBranchSpec (start finish)
open ProverResponseLaw (insert)
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d q n : ℕ} {A : Type} [Fintype A]

theorem relocate (f : Fin q ↪ Fin n) (onto : Function.Surjective f)
    (s : Fin d ↪ Fin (2^q)) (g : A → Fin d ↪ Fin (2^q))
    (s' : Fin d ↪ Fin (2^n)) (g' : A → Fin d ↪ Fin (2^n))
    (K : A → Operator d) (W : Word q)
    (lead : ∀ i, (basis n).symm (s' i) ∘ f = (basis q).symm (s i))
    (tail : ∀ a i, (basis n).symm (g' a i) ∘ f = (basis q).symm (g a i))
    (H : run W * insert s = ∑ a, insert (g a) * K a) :
    run (rename f W) * insert s' = ∑ a, insert (g' a) * K a := by
  ext i j : 1
  obtain ⟨y,rfl⟩ := (basis n).surjective i
  have one : (run (rename f W) * insert s') (basis n y) j =
      (run W * insert s) (basis q (y ∘ f)) j := by
    rw [OwfCommit.NativeResponseSectors.multiply_insert,
      OwfCommit.NativeResponseSectors.multiply_insert]
    have rew := run_rename f W y ((basis n).symm (s' j))
    rw [Equiv.apply_symm_apply,lead,Equiv.apply_symm_apply,
      ite_eq_left (fun i bad => (bad (onto i)).elim)] at rew
    exact rew
  rw [one,H,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  have eq : basis q (y ∘ f) = g a b ↔ basis n y = g' a b := by
    have left : basis q (y ∘ f) = g a b ↔ y ∘ f = (basis q).symm (g a b) := by
      rw [← (basis q).symm.injective.eq_iff,Equiv.symm_apply_apply]
    have right : basis n y = g' a b ↔ y = (basis n).symm (g' a b) := by
      rw [← (basis n).symm.injective.eq_iff,Equiv.symm_apply_apply]
    rw [left,right,← tail]
    exact ⟨fun h => funext fun i => by obtain ⟨j,rfl⟩ := onto i; exact congrFun h j,
      fun h => congrArg (· ∘ f) h⟩
  simp only [ProverResponseLaw.insert,eq]

variable (p c b : ℕ)

def move {q : ℕ} (width : q = p+c) : Fin (q+b+2) ↪ Fin (p+(c+(b+2))) where
  toFun i := ⟨if i.val < 2 then p+c+b+i.val else i.val-2,by split <;> omega⟩
  inj' := by
    intro x y eq
    have h := congrArg Fin.val eq
    dsimp only at h
    apply Fin.ext
    split_ifs at h <;> omega

theorem move_onto {q : ℕ} (width : q = p+c) : Function.Surjective (move p c b width) := by
  intro i
  by_cases h : i.val < p+c+b
  · refine ⟨⟨i.val+2, by omega⟩,Fin.ext ?_⟩
    change (if i.val+2 < 2 then p+c+b+(i.val+2) else i.val+2-2) = i.val
    split <;> omega
  · refine ⟨⟨i.val-(p+c+b),by omega⟩,Fin.ext ?_⟩
    change (if i.val-(p+c+b) < 2 then p+c+b+(i.val-(p+c+b)) else i.val-(p+c+b)-2) = i.val
    split <;> omega

theorem move_bits (x : Bits p) (u : Bits c) (y : Bits b) :
    Fin.append x (Fin.append u (Fin.append y (zeros 2))) ∘ move p c b rfl =
      Fin.cons false (Fin.cons false (Fin.append (Fin.append x u) y)) := by
  have high (i : Fin 2) :
      Fin.append x (Fin.append u (Fin.append y (zeros 2)))
        (move p c b rfl (⟨i.val, by omega⟩ : Fin (p+c+b+2))) = false := by
    have place : move p c b rfl (⟨i.val, by omega⟩ : Fin (p+c+b+2)) =
        Fin.natAdd p (Fin.natAdd c (Fin.natAdd b i)) := by
      apply Fin.ext
      change (if i.val < 2 then p+c+b+i.val else i.val-2) = p+(c+(b+i.val))
      rw [ite_eq_left i.isLt]
      omega
    rw [place,Fin.append_right,Fin.append_right,Fin.append_right]
    rfl
  funext i
  simp only [Function.comp_apply]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · exact high 0
  · exact high 1
  · rw [Fin.cons_succ,Fin.cons_succ]
    revert l
    refine Fin.addCases (fun a => ?_) (fun a => ?_)
    · rw [Fin.append_left]
      revert a
      refine Fin.addCases (fun v => ?_) (fun v => ?_)
      · have pos : move p c b rfl (Fin.castAdd b (Fin.castAdd c v)).succ.succ =
            Fin.castAdd (c+(b+2)) v := Fin.ext rfl
        rw [pos,Fin.append_left,Fin.append_left]
      · have pos : move p c b rfl (Fin.castAdd b (Fin.natAdd p v)).succ.succ =
            Fin.natAdd p (Fin.castAdd (b+2) v) := Fin.ext rfl
        rw [pos,Fin.append_right,Fin.append_left,Fin.append_right]
    · have pos : move p c b rfl (Fin.natAdd (p+c) a).succ.succ =
          Fin.natAdd p (Fin.natAdd c (Fin.castAdd 2 a)) := by
        apply Fin.ext
        change (if p+c+a.val+1+1 < 2 then p+c+b+(p+c+a.val+1+1)
          else p+c+a.val+1+1-2) = p+(c+a.val)
        split <;> omega
      rw [pos,Fin.append_right,Fin.append_right,Fin.append_left,Fin.append_right]

end
end OwfCommit.RootCircuitPort
