import OwfCommit.Circuits.Frontier.Channels
import OwfCommit.Simulation.Coherent.Scatter

/-!
# Moving the input and output ports of a Frontier circuit

All calculations below concern the entire PMF. The spectator wires are
included in that PMF until the specified output projection.
-/
namespace OwfCommit.CanonicalCircuit

open Cslib.Quantum (Circuit inputState)
open FrontierCircuit (interpret interpret_measure)
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open CoherentSimulationScatter (fill inside outside)
open CircuitWiring (rename)
open SimulatorCost (run run_append)
open Matrix
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {q p d n : ℕ}

def load (p a : ℕ) (x : Bits d) : Bits p :=
  inputState p (List.replicate a false ++ List.ofFn x)

def field (a : ℕ) (h : a+n ≤ p) (x : Bits p) : Bits n := fun j =>
  x ⟨a+j.val,by omega⟩

theorem load_bit (a : ℕ) (h : a+d ≤ p) (x : Bits d) (j : Fin d) :
    load p a x ⟨a+j.val,by omega⟩ = x j := by
  simp [load,inputState,List.getD_eq_getElem?_getD,j.isLt]

theorem load_zero (a : ℕ) (x : Bits d) (j : Fin p)
    (e : j.val < a ∨ a+d ≤ j.val) : load p a x j = false := by
  rcases e with h|h
  · simp [load,inputState,List.getD_eq_getElem?_getD,List.getElem?_append,h]
  · have hy : (List.replicate a false ++ List.ofFn x).length ≤ j.val := by simpa using h
    simp only [load,inputState,List.getD_eq_getElem?_getD,List.getElem?_eq_none hy,
      Option.getD_none]

def scatter (e : Fin q ↪ Fin p) : Bits q → Bits p := fill e (fun _ => false)

theorem scatter_bit (e : Fin q ↪ Fin p) (x : Bits q) (j : Fin q) :
    scatter e x (e j) = x j := congrFun (inside _ _ _) j

theorem scatter_zero (e : Fin q ↪ Fin p) (x : Bits q) (j : Fin p)
    (h : j ∉ Set.range e) : scatter e x j = false := by
  rw [scatter,fill,dite_eq_right h]

theorem map_at {X Y : Type} (μ : PMF X) (f : X → Y) (inj : Function.Injective f) (x : X) :
    (μ.map f) (f x) = μ x := by
  rw [PMF.map_apply,tsum_eq_single x]
  · simp
  · intro i h
    simp [inj.eq_iff,Ne.symm h]

theorem rename_law (e : Fin q ↪ Fin p) (w : Steps q) (x : Bits q) :
    Circuit.measure (interpret (rename e w)) (scatter e x) =
      (Circuit.measure (interpret w) x).map (scatter e) := by
  have back : Function.LeftInverse (fun y => y ∘ e) (scatter e) := inside _ _
  ext y
  by_cases h : y ∈ Set.range (scatter e)
  · obtain ⟨z,rfl⟩ := h
    rw [map_at _ _ back.injective,interpret_measure,interpret_measure,
      CircuitWiringInsert.run_inside e (scatter e) (inside _ _) (outside _ _) w z x]
  · have miss : y ≠ scatter e (y ∘ e) := fun u => h ⟨_,u.symm⟩
    rw [interpret_measure,CircuitWiringInsert.run_entry e (scatter e)
      (inside _ _) (outside _ _) w y x,ite_eq_right miss,PMF.map_apply]
    have off (z : Bits q) : scatter e z ≠ y := fun a => h ⟨z,a⟩
    have off' (z : Bits q) : y ≠ scatter e z := (off z).symm
    simp [off']

def Acts (u : Steps p) (π : Bits p → Bits p) : Prop :=
  ∀ x i, run u i (basis p x) = if i = basis p (π x) then 1 else 0

theorem before (u v : Steps p) (π : Bits p → Bits p) (h : Acts u π) (x : Bits p) :
    Circuit.measure (interpret (u ++ v)) x = Circuit.measure (interpret v) (π x) := by
  ext y
  rw [interpret_measure,interpret_measure,run_append,Matrix.mul_apply]
  simp only [h x,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem after (u v : Steps p) (π : Bits p → Bits p) (h : Acts v π)
    (bij : Function.Bijective π) (x : Bits p) :
    Circuit.measure (interpret (u ++ v)) x =
      (Circuit.measure (interpret u) x).map π := by
  ext y
  obtain ⟨z,rfl⟩ := bij.2 y
  rw [map_at _ _ bij.1,interpret_measure,interpret_measure,run_append,Matrix.mul_apply,
    ← (basis p).sum_comp]
  unfold Acts at h
  simp only [h,Equiv.apply_eq_iff_eq,bij.1.eq_iff,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end
end OwfCommit.CanonicalCircuit
