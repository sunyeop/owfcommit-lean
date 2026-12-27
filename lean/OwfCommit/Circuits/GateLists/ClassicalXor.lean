import OwfCommit.Circuits.GateLists.ClassicalTranslation

/-!
# A uniform reversible XOR oracle in Cslib

The destination register may start in any basis state. The joint operator
identity includes arbitrary superpositions, correlations with the input,
and an unrestricted reference. Applying the same circuit twice restores
the entire initialized subspace, with the temporary wires again clean.
-/
namespace OwfCommit.CircuitClassical

open Cslib.Quantum (Circuit ket inputState inputState_append_replicate_false)
open FiniteGateSet (basis)
open CircuitBasis (input input_desc)
open FrontierCircuit (operator operator_eq)
open FrontierCircuit.Control (Static ofGenerated ofGenerated_eq)
open UniformTuringMachine (Polynomial)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

def XorOracle (f : Message → Message) (c : ℕ → ℕ) (B : Static (data c)) : Prop :=
  ∀ n (x : Bits n), operator (B.atSize n) * insert (input (data c n) (B.extra n) x) =
    insert (input (data c n) (B.extra n) x) * xorGate f c n x

theorem compile_xor (f : Message → Message) (h : Polynomial List.length id f) :
    ∃ (c : ℕ → ℕ) (B : Static (data c)), Correct f c B ∧ XorOracle f c B := by
  obtain ⟨D,bound,ok⟩ :=
    CircuitBoolean.of_computes ((UniformTuringMachine.computes_iff f).mp h)
  obtain ⟨B,yes,cost,gates⟩ :=
    FrontierCircuit.Control.compile (ofGenerated (issued f D.capacity) (generated f D ok))
  refine ⟨D.capacity,B,⟨bound,implemented_entry yes,cost,gates⟩,?_⟩
  intro n x
  rw [yes n x,ofGenerated_eq,operator_eq,issued_eq]

variable {c : ℕ → ℕ} {f : Message → Message} {B : Static (data c)}

theorem XorOracle.uncompute (h : XorOracle f c B) (n : ℕ) (x : Bits n) :
    operator (B.atSize n) * operator (B.atSize n) * insert (input (data c n) (B.extra n) x) =
      insert (input (data c n) (B.extra n) x) := by
  rw [Matrix.mul_assoc,h n x,← Matrix.mul_assoc,h n x,Matrix.mul_assoc,xorGate_sq,Matrix.mul_one]

theorem XorOracle.cross (h : XorOracle f c B) (n r : ℕ) (x y : Bits n)
    (ρ : Operator (2^data c n*r)) :
    extend r (operator (B.atSize n)) * B.place n r x y ρ * (extend r (operator (B.atSize n)))ᴴ =
      B.place n r x y (extend r (xorGate f c n x) * ρ * (extend r (xorGate f c n y))ᴴ) := by
  let X := insert (input (data c n) (B.extra n) x)
  let Y := insert (input (data c n) (B.extra n) y)
  calc
    _ = extend r (operator (B.atSize n) * X) * ρ *
        (extend r (operator (B.atSize n) * Y))ᴴ := by
      simp only [Static.place,X,Y,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      unfold X Y
      rw [h n x,h n y]
      simp only [Static.place,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem XorOracle.joint (h : XorOracle f c B) (n r : ℕ)
    (ρ : Bits n → Bits n → Operator (2^data c n*r)) :
    extend r (operator (B.atSize n)) * (∑ x, ∑ y, B.place n r x y (ρ x y)) *
        (extend r (operator (B.atSize n)))ᴴ =
      ∑ x, ∑ y, B.place n r x y (extend r (xorGate f c n x) * ρ x y *
        (extend r (xorGate f c n y))ᴴ) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,h.cross]

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem XorOracle.entry (h : XorOracle f c B) (n : ℕ) (x : Bits n)
    (i : Fin (2^data c n)) (j : Fin (2^B.wires n)) :
    operator (B.atSize n) j (input (data c n) (B.extra n) x i) =
      if j = input (data c n) (B.extra n) x (translation f c n x i) then 1 else 0 := by
  rw [← OwfCommit.NativeResponseSectors.multiply_insert (operator (B.atSize n))
    (input (data c n) (B.extra n) x) j i,h n x,Matrix.mul_apply]
  simp only [xorGate,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem XorOracle.run (h : XorOracle f c B) (n : ℕ) (x : Bits n) (i : Fin (2^data c n)) :
    Circuit.run (B.atSize n) ((basis _).symm (input (data c n) (B.extra n) x i)) =
      ket ((basis _).symm (input (data c n) (B.extra n) x (translation f c n x i))) := by
  have e (j : Bits (B.wires n)) :
      (Circuit.matrix (B.atSize n)).val j ((basis _).symm (input (data c n) (B.extra n) x i)) =
        if j = (basis _).symm (input (data c n) (B.extra n) x (translation f c n x i))
          then 1 else 0 := by
    simpa only [operator,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.eq_symm_apply]
      using h.entry n x i (basis _ j)
  ext y
  rw [Circuit.run,Circuit.eval,Cslib.Quantum.unitaryEquiv_apply]
  simp [mulVec,dotProduct,e]

open private OwfCommit.CircuitClassical.inputState_ofFn from OwfCommit.Circuits.GateLists.Classical

theorem field_state (B : Static (data c)) (n : ℕ) (x : Bits n) (z : Bits (c n+1)) :
    (basis _).symm (input (data c n) (B.extra n) x (field z)) =
      inputState (B.wires n) (List.ofFn z ++ List.ofFn x) := by
  have row : List.ofFn ((basis _).symm (input (data c n) (B.extra n) x (field z))) =
      List.ofFn z ++ List.ofFn x ++ List.replicate (B.extra n) false := by
    rw [input_desc,field_desc]
  rw [← inputState_append_replicate_false (n := B.extra n),← row,
    OwfCommit.CircuitClassical.inputState_ofFn]

theorem XorOracle.native (h : XorOracle f c B) (n : ℕ) (x : Bits n) (z : Bits (c n+1)) :
    Circuit.run (B.atSize n) (inputState (B.wires n) (List.ofFn z ++ List.ofFn x)) =
      ket (inputState (B.wires n)
        (List.ofFn (fun i => z i ^^ CircuitNP.seed (c n) (f (List.ofFn x)) i) ++ List.ofFn x)) := by
  have e := h.run n x (field z)
  rw [translation_field,field_state,field_state] at e
  exact e

end
end OwfCommit.CircuitClassical
