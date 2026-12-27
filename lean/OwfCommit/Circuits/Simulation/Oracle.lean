import OwfCommit.Circuits.Simulation.OracleControl
import OwfCommit.Circuits.Simulation.OracleUnitary

/-!
# Coherent control of the exact oracle

A clean physical insertion for each value of the control identifies two
orthogonal copies of the full logical input-target space. The control
zero block is the identity and the control one block is U_f. The same
operator equality covers the cross terms between the two control values.
-/
namespace OwfCommit.CircuitOracle

open Cslib.Quantum (Circuit inputState)
open FiniteGateSet (basis)
open CanonicalCircuit (Evaluated)
open FrontierCircuit (operator)
open FrontierCircuit.Control (Static)
open ProverResponseLaw (insert)
open RewindCircuit (Rect extend extend_mul)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

variable {d : ℕ → ℕ} {f : FunctionFamily d} {C : Static (controlWidth d)}

theorem codes (n m : ℕ) (j : Fin (2^n * 2^m)) :
    ∃ (x : Bits n) (z : Bits m), j = code x z := by
  obtain ⟨⟨i,k⟩,rfl⟩ := (pair n m).surjective j
  exact ⟨(basis n).symm i,(basis m).symm k,by simp [code]⟩

def lead (n m : ℕ) (b : Bool) : Fin (2^n * 2^m) ↪ Fin (2^(n+1) * 2^m) where
  toFun j :=
    let p := (pair n m).symm j
    pair (n+1) m (basis _ (command b ((basis n).symm p.1)),p.2)
  inj' i j e := by
    have a := (pair (n+1) m).injective e
    have u := (basis (n+1)).injective (congrArg Prod.fst a)
    apply (pair n m).symm.injective
    have t := congrArg Prod.snd a
    refine Prod.ext ?_ t
    apply (basis n).symm.injective
    funext k
    simpa only [command,Fin.cons_succ] using congrFun u k.succ

theorem lead_code (n m : ℕ) (b : Bool) (x : Bits n) (z : Bits m) :
    lead n m b (code x z) = code (command b x) z := by
  simp only [lead,Function.Embedding.coeFn_mk,code,Equiv.symm_apply_apply]

theorem lead_bit (n m : ℕ) (b : Bool) (i : Fin (2^n * 2^m)) :
    (basis (n+1)).symm ((pair (n+1) m).symm (lead n m b i)).1 0 = b := by
  simp [lead,command]

theorem toggle_lead (f : FunctionFamily d) (n : ℕ) (b : Bool)
    (i : Fin (2^n * 2^d n)) :
    toggle (controlled f) (n+1) (lead n (d n) b i) =
      lead n (d n) b (if b then toggle f n i else i) := by
  obtain ⟨x,z,rfl⟩ := codes n (d n) i
  rw [lead_code,toggle_code,controlled_at]
  cases b <;> simp [toggle_code,lead_code,controlWidth]

def selected (d : ℕ → ℕ) (n : ℕ) (b : Bool) :
    Fin (2^n * 2^d n) ↪ Fin (2^(n+1) * 2^controlWidth d (n+1)) := lead n (d n) b

theorem toggle_selected (f : FunctionFamily d) (n : ℕ) (b : Bool)
    (i : Fin (2^n * 2^d n)) :
    toggle (controlled f) (n+1) (selected d n b i) =
      selected d n b (if b then toggle f n i else i) := toggle_lead f n b i

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

theorem U_control (f : FunctionFamily d) (n : ℕ) (b : Bool) :
    U (controlled f) (n+1) * insert (selected d n b) =
      insert (selected d n b) * (if b then U f n else 1) := by
  ext j i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,U,toggle_selected]
  cases b
  · simp [ProverResponseLaw.insert]
  · simp [Matrix.mul_apply,U,mul_ite,ProverResponseLaw.insert]

/-- Insert logical (x,z) as physical (z,b,x,zero work). -/
def branch (C : Static (controlWidth d)) (n : ℕ) (b : Bool) :
    Rect (2^n * 2^d n) (2^C.wires (n+1)) := init C (n+1) * insert (selected d n b)

theorem branch_isometry (C : Static (controlWidth d)) (n : ℕ) (b : Bool) :
    (branch C n b)ᴴ * branch C n b = 1 := by
  rw [branch,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (init C (n+1))ᴴ,
    init_isometry,Matrix.one_mul,OwfCommit.ProverResponseLaw.insert_isometry]

theorem branch_orthogonal (C : Static (controlWidth d)) (n : ℕ) (b a : Bool) (ne : b ≠ a) :
    (branch C n b)ᴴ * branch C n a = 0 := by
  rw [branch,branch,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (init C (n+1))ᴴ,
    init_isometry,Matrix.one_mul]
  have apart (i j : Fin (2^n * 2^d n)) : selected d n b i ≠ selected d n a j := by
    intro eq
    have eq' : lead n (d n) b i = lead n (d n) a j := eq
    exact ne ((lead_bit n (d n) b i).symm.trans
      ((congrArg (fun k => (basis (n+1)).symm ((pair (n+1) (d n)).symm k).1 0) eq').trans
        (lead_bit n (d n) a j)))
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases same : k = selected d n b i
  · subst k
    simp [ProverResponseLaw.insert,apart]
  · simp [ProverResponseLaw.insert,same]

theorem Realizes.branch_action (h : Realizes (controlled f) C) (n : ℕ) (b : Bool) :
    operator (C.atSize (n+1)) * branch C n b =
      branch C n b * (if b then U f n else 1) := by
  rw [branch,← Matrix.mul_assoc,h.exact,Matrix.mul_assoc,U_control,Matrix.mul_assoc]

/-- This statement includes unequal control indices, so it permits
entangled quantum controls as well as fixed classical controls. -/
theorem Realizes.controlled_joint (h : Realizes (controlled f) C)
    (n r : ℕ) (b a : Bool) (ρ : Operator ((2^n * 2^d n)*r)) :
    extend r (operator (C.atSize (n+1))) *
        (extend r (branch C n b) * ρ * (extend r (branch C n a))ᴴ) *
        (extend r (operator (C.atSize (n+1))))ᴴ =
      extend r (branch C n b) *
        (extend r (if b then U f n else 1) * ρ * (extend r (if a then U f n else 1))ᴴ) *
        (extend r (branch C n a))ᴴ := by
  calc
    _ = extend r (operator (C.atSize (n+1)) * branch C n b) * ρ *
        (extend r (operator (C.atSize (n+1)) * branch C n a))ᴴ := by
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [h.branch_action,h.branch_action]
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The logical basis insertion used by the channel law is exactly the
same zero-extended bit string used in the Cslib execution theorem. -/
theorem address_state (B : Static d) (n : ℕ) (x : Bits n) (z : Bits (d n)) :
    (basis _).symm (address B n (code x z)) =
      inputState (B.wires n) (List.ofFn z ++ List.ofFn x) := by
  rw [code,address_pair,Equiv.symm_apply_apply,native_state]

private theorem append_operator {q : ℕ} (A D : Circuit q) :
    operator (A ++ D) = operator D * operator A := by
  rw [operator,operator,operator,Circuit.matrix_append,Submonoid.coe_mul,
    Matrix.submatrix_mul_equiv]

/-- Two actual forward calls undo one another, including on an
arbitrarily correlated reference and without intermediate measurement. -/
theorem Realizes.twice_joint {B : Static d} (h : Realizes f B) (n r : ℕ)
    (ρ : Operator ((2^n * 2^d n)*r)) :
    extend r (operator (B.atSize n ++ B.atSize n)) *
        (extend r (init B n) * ρ * (extend r (init B n))ᴴ) *
        (extend r (operator (B.atSize n ++ B.atSize n)))ᴴ =
      extend r (init B n) * ρ * (extend r (init B n))ᴴ := by
  calc
    _ = extend r (operator (B.atSize n ++ B.atSize n) * init B n) * ρ *
        (extend r (operator (B.atSize n ++ B.atSize n) * init B n))ᴴ := by
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [append_operator,h.twice]

theorem access (f : FunctionFamily d) (h : Evaluated f) :
    ∃ (B : Static d) (C : Static (controlWidth d)), Realizes f B ∧ Realizes (controlled f) C := by
  obtain ⟨B,H⟩ := compile f h
  obtain ⟨C,K⟩ := compile_controlled f h
  exact ⟨B,C,H,K⟩

end
end OwfCommit.CircuitOracle
