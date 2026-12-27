import OwfCommit.Arguments.Initialization.Word
import OwfCommit.Circuits.Wiring.Insert
import OwfCommit.Simulation.Coherent.Shape

/-! A cyclic wire permutation moves the two clean phase wires behind
the controller workspace, giving the sender its exact memory prefix. -/
namespace OwfCommit.ProverInitializationRotate

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup workspace physical place bits of_bits zeroes zeroes_len
  desc_place lead)
open CoherentSimulationPad (memory zeros unzero)
open ProverInitializationWord (position position_bits position_zero)
open CircuitWiring (rename)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable (q : ℕ)

def addr (i : Fin (q+2)) : Fin (q+2) :=
  ⟨if i.val < 2 then q + i.val else i.val - 2,by split <;> omega⟩

def read (j : Fin (q+2)) : Fin (q+2) :=
  ⟨if j.val < q then j.val + 2 else j.val - q,by split <;> omega⟩

theorem left (i) : read q (addr q i) = i := by
  apply Fin.ext
  simp only [read,addr]
  split_ifs <;> omega

theorem right (j) : addr q (read q j) = j := by
  apply Fin.ext
  simp only [read,addr]
  split_ifs <;> omega

def wire : Fin (q+2) ↪ Fin (q+2) := ⟨addr q,Function.LeftInverse.injective (left q)⟩

def shift (x : Bits (q+2)) : Bits (q+2) := x ∘ read q

theorem inside (x : Bits (q+2)) : shift q x ∘ wire q = x := by
  funext i
  exact congrArg x (left q i)

def lift := CircuitWiringInsert.insert (wire q) (shift q) (inside q)

theorem shifted (x : Bits (q+2)) :
    List.ofFn (shift q x) = (List.ofFn x).drop 2 ++ (List.ofFn x).take 2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_drop,List.length_take]
    omega
  intro i h h'
  rw [List.getElem_ofFn]
  have len : ((List.ofFn x).drop 2).length = q := by simp
  by_cases a : i < q
  · rw [List.getElem_append_left (by omega),List.getElem_drop,List.getElem_ofFn]
    apply congrArg x
    apply Fin.ext
    simp only [read,ite_eq_left a]
    omega
  · rw [List.getElem_append_right (by omega),List.getElem_take,List.getElem_ofFn]
    apply congrArg x
    apply Fin.ext
    simp only [read,ite_eq_right a,len]

theorem execute (W : List (Step gates (2^(q+2)))) :
    run (rename (wire q) W) * insert (lift q) = insert (lift q) * run W := by
  apply CircuitWiringInsert.run_insert
  intro _ _ i h
  exact (h ⟨read q i,right q i⟩).elim

variable (B : Setup) (M : Machine)

def tag {w : ℕ} (i : Fin (2^w)) : Fin (2^(w+2)) :=
  position w (e := 2) 0 i

theorem tag_bits {w : ℕ} (i : Fin (2^w)) :
    List.ofFn ((basis _).symm (tag i)) = List.ofFn ((basis _).symm i) ++ [false,false] :=
  position_zero w 2 i

theorem injective {w : ℕ} : Function.Injective (tag (w := w)) :=
  (position w (e := 2) 0).injective

theorem tag_zero (w : ℕ) : tag (w := w) 0 = 0 := by
  apply (basis _).symm.injective
  apply List.ofFn_injective
  rw [tag_bits,unzero,unzero,CoherentSimulationShape.of_zero,CoherentSimulationShape.of_zero,
    CoherentSimulationShape.zeroes_add]
  rfl

theorem place_eq {v : List Bool} (len : v.length = workspace B M) :
    (place B M rfl v).trans (lift (B.p+workspace B M)) =
      position B.p (tag (basis _ (bits (workspace B M) v))) := by
  ext i : 1
  apply (basis _).symm.injective
  apply List.ofFn_injective
  refine Eq.trans ?_ (position_bits B.p (tag (basis _ (bits (workspace B M) v))) i).symm
  rw [tag_bits,Equiv.symm_apply_apply,of_bits len]
  change List.ofFn ((basis _).symm (basis _ (shift _ ((basis _).symm (place B M rfl v i))))) = _
  rw [Equiv.symm_apply_apply,shifted]
  have eq : List.ofFn ((basis _).symm (place B M rfl v i)) =
      false :: false :: (List.ofFn ((basis _).symm i) ++ v) := desc_place B M rfl v len i
  rw [eq,← List.append_assoc]
  rfl

theorem initial :
    (place B M rfl (zeroes (workspace B M))).trans (lift (B.p+workspace B M)) =
      position B.p (e := workspace B M+2) 0 := by
  have z : basis (workspace B M) (bits _ (zeroes (workspace B M))) = 0 := by
    apply (basis _).symm.injective
    apply List.ofFn_injective
    rw [Equiv.symm_apply_apply,of_bits (zeroes_len _),unzero,CoherentSimulationShape.of_zero]
  rw [place_eq B M (zeroes_len _),z,tag_zero]

end
end OwfCommit.ProverInitializationRotate
