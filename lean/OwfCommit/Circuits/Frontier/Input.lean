import OwfCommit.Circuits.Frontier.Family

/-!
# A common input and the entire measurement distribution

Two different register conventions are joined by the basis equivalence.
The proof first compares all bit strings, before restricting attention
to the n candidate wires. No independence assumption is made on any
register after the circuit runs.
-/
namespace OwfCommit.FrontierCircuit.Family

open Cslib.Quantum (Circuit inputState inputState_append_replicate_false)
open CircuitStandard (image image_list candidate)
open CircuitBasis (input input_desc ports born born_apply front)
open UniformInverter (zeroBasis)
open FiniteGateSet (basis)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open CoherentSimulationShape (bits of_bits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

variable {d : ℕ → ℕ} (A : Family d)

theorem initial_eq (n : ℕ) (y : Bits (d n)) :
    basis (A.wires n) (A.initial n y) =
      input (A.data n) (A.ancilla n) (image (d := d) A.reserve n y) (zeroBasis _) := by
  let l := List.replicate (A.data n+n+1) false ++ List.ofFn y
  let z := A.reserve n + A.ancilla n
  have len : (l ++ List.replicate z false).length = A.wires n := by
    simp only [l,z,wires,width,List.length_append,List.length_replicate,List.length_ofFn]
    omega
  have h : A.initial n y = bits _ (l ++ List.replicate z false) := by
    change inputState (A.wires n) l = _
    rw [← inputState_append_replicate_false (n := z)]
    funext i
    simp [inputState,bits,List.getD_eq_getElem?_getD]
  apply (basis (A.wires n)).symm.injective
  apply List.ofFn_injective
  rw [Equiv.symm_apply_apply,h,of_bits len]
  change _ = List.ofFn ((basis (A.data n + (ports d A.reserve n + A.ancilla n))).symm
    (input (A.data n) (A.ancilla n) (image (d := d) A.reserve n y) (zeroBasis _)))
  rw [input_desc,image_list]
  simp only [l,z,zeroBasis,Equiv.symm_apply_apply,List.ofFn_const,List.replicate_add,
    List.append_assoc,List.replicate_one,List.cons_append,List.nil_append]

def joint (n : ℕ) (y : Bits (d n)) :=
  born (A.data n) (A.ancilla n) (image (d := d) A.reserve n y) (A.toStandard.word n)

private theorem reindex (q : ℕ) (μ : PMF (Fin (2^q))) (x : Bits q) :
    (μ.map (basis q).symm) x = μ (basis q x) := by
  rw [PMF.map_apply,tsum_eq_single (basis q x)]
  · simp
  · intro j h
    simp [Equiv.eq_symm_apply,Ne.symm h]

theorem measure (n : ℕ) (y : Bits (d n)) :
    Circuit.measure (A.circuit n) (A.initial n y) =
      (A.joint n y).map (basis (A.wires n)).symm := by
  ext x
  rw [reindex,circuit_eq,interpret_measure,initial_eq]
  exact (born_apply _ _ _).symm

private theorem project (q m a : ℕ) (j : Fin (2^(q+(m+a)))) (k : Fin q) :
    (basis (q+(m+a))).symm j (Fin.castAdd (m+a) k) =
      (basis q).symm (front q m a j) k := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (pairBasis q (m+a)).surjective j
  unfold front
  rw [Equiv.symm_apply_apply,pairBasis_apply,Equiv.symm_apply_apply,Fin.append_left]

theorem output_eq (n : ℕ) :
    A.output n ∘ (basis (A.wires n)).symm =
      candidate n (A.data n) (A.range n) ∘ front (A.data n) (ports d A.reserve n) (A.ancilla n) := by
  funext j i
  let k : Fin (A.data n) := ⟨1+i.val,by have := A.range n; omega⟩
  exact project (A.data n) (ports d A.reserve n) (A.ancilla n) j k

theorem answers_eq (n : ℕ) (y : Bits (d n)) :
    A.answers n y = A.toStandard.answers A.range n y := by
  rw [answers,A.measure,PMF.map_comp,A.output_eq]
  unfold CircuitStandard.Circuit.answers CircuitStandard.Circuit.measure
  rw [PMF.map_comp]
  rfl

theorem ofStandard_answers (B : CircuitStandard.Circuit d) (h : ∀ n, n+1 ≤ B.data n)
    (n : ℕ) (y : Bits (d n)) : (ofStandard B h).answers n y = B.answers h n y := by
  rw [answers_eq]
  unfold CircuitStandard.Circuit.answers CircuitStandard.Circuit.measure
  rw [roundtrip]
  rfl

end
end OwfCommit.FrontierCircuit.Family
