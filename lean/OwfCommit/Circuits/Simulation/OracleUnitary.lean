import OwfCommit.Circuits.Simulation.OracleBase
import OwfCommit.Circuits.Frontier.Ports

/-!
# The logical oracle U_f and its physical realization

The logical basis is ordered as (x,z), with dimensions 2^n and 2^d(n).
An isometric insertion permutes the two fields and supplies clean work
wires. The ideal oracle is self-adjoint. The adjoint of the physical
circuit agrees with its forward action on this initialized subspace.
-/
namespace OwfCommit.CircuitOracle

open FiniteGateSet (basis)
open CircuitBasis (input)
open FrontierCircuit (operator)
open FrontierCircuit.Control (Static)
open CHVStartupWirePadding (pairBasis)
open ProverResponseLaw (insert)
open RewindCircuit (Rect extend extend_mul)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000

variable {d : ℕ → ℕ} {f : FunctionFamily d} {B : Static d}

def pair (n m : ℕ) : Fin (2^n) × Fin (2^m) ≃ Fin (2^n * 2^m) := finProdFinEquiv

def code {n m : ℕ} (x : Bits n) (z : Bits m) : Fin (2^n * 2^m) :=
  pair n m (basis n x,basis m z)

def toggle (f : FunctionFamily d) (n : ℕ) (j : Fin (2^n * 2^d n)) : Fin (2^n * 2^d n) :=
  let p := (pair n (d n)).symm j
  pair n (d n) (p.1,addBits (f n ((basis n).symm p.1)) p.2)

theorem toggle_code (f : FunctionFamily d) (n : ℕ) (x : Bits n) (z : Bits (d n)) :
    toggle f n (code x z) = code x (fun i => z i ^^ f n x i) := by
  simp only [toggle,code,Equiv.symm_apply_apply,add_bits]

theorem toggle_twice (f : FunctionFamily d) (n : ℕ) : Function.Involutive (toggle f n) := by
  intro j
  simp only [toggle,Equiv.symm_apply_apply,add_twice,Prod.mk.eta,Equiv.apply_symm_apply]

def U (f : FunctionFamily d) (n : ℕ) : Operator (2^n * 2^d n) :=
  fun j i => if j = toggle f n i then 1 else 0

theorem U_entry (f : FunctionFamily d) (n : ℕ) (x : Bits n) (z : Bits (d n))
    (j : Fin (2^n * 2^d n)) :
    U f n j (code x z) = if j = code x (fun i => z i ^^ f n x i) then 1 else 0 := by
  rw [U,toggle_code]

theorem U_sq (f : FunctionFamily d) (n : ℕ) : U f n * U f n = 1 := by
  ext j i : 1
  simp [Matrix.mul_apply,U,mul_ite,toggle_twice f n _,Matrix.one_apply]

theorem U_adjoint (f : FunctionFamily d) (n : ℕ) : (U f n)ᴴ = U f n := by
  ext i j : 1
  have e : j = toggle f n i ↔ i = toggle f n j := by
    constructor <;> rintro rfl <;> exact (toggle_twice f n _).symm
  simp only [Matrix.conjTranspose_apply,U,e]
  split <;> simp

theorem U_unitary (f : FunctionFamily d) (n : ℕ) : U f n ∈ Matrix.unitaryGroup _ ℂ := by
  constructor <;> change _ = (1 : Operator (2^n * 2^d n))
  · change (U f n)ᴴ * U f n = _
    rw [U_adjoint,U_sq]
  · change U f n * (U f n)ᴴ = _
    rw [U_adjoint,U_sq]

/-- The paper's logical ordering maps to the physical registers z, x, work. -/
def address (B : Static d) (n : ℕ) : Fin (2^n * 2^d n) ↪ Fin (2^B.wires n) where
  toFun j :=
    let p := (pair n (d n)).symm j
    input (d n) (B.extra n) ((basis n).symm p.1) p.2
  inj' i j e := by
    have a := (pairBasis (d n) (n+B.extra n)).injective e
    have b := (basis (n+B.extra n)).injective (congrArg Prod.snd a)
    apply (pair n (d n)).symm.injective
    refine Prod.ext ?_ (congrArg Prod.fst a)
    apply (basis n).symm.injective
    funext k
    simpa only [Fin.append_left] using congrFun b (Fin.castAdd (B.extra n) k)

theorem address_pair (B : Static d) (n : ℕ) (i : Fin (2^n)) (j : Fin (2^d n)) :
    address B n (pair n (d n) (i,j)) =
      input (d n) (B.extra n) ((basis n).symm i) j := by
  simp only [address,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply]

def init (B : Static d) (n : ℕ) : Rect (2^n * 2^d n) (2^B.wires n) := insert (address B n)

open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem init_isometry (B : Static d) (n : ℕ) : (init B n)ᴴ * init B n = 1 :=
  OwfCommit.ProverResponseLaw.insert_isometry _

theorem Realizes.exact (h : Realizes f B) (n : ℕ) :
    operator (B.atSize n) * init B n = init B n * U f n := by
  ext i j : 1
  obtain ⟨⟨x,z⟩,rfl⟩ := (pair n (d n)).surjective j
  rw [init,OwfCommit.NativeResponseSectors.multiply_insert,address_pair,h.entry,Matrix.mul_apply]
  simp only [U,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    toggle,Equiv.symm_apply_apply,ProverResponseLaw.insert,address_pair]

theorem Realizes.twice (h : Realizes f B) (n : ℕ) :
    operator (B.atSize n) * operator (B.atSize n) * init B n = init B n := by
  rw [Matrix.mul_assoc,h.exact,← Matrix.mul_assoc,h.exact,Matrix.mul_assoc,U_sq,Matrix.mul_one]

theorem Realizes.adjoint (h : Realizes f B) (n : ℕ) :
    (operator (B.atSize n))ᴴ * init B n = operator (B.atSize n) * init B n := by
  have gram : (operator (B.atSize n))ᴴ * operator (B.atSize n) = 1 :=
    Unitary.coe_star_mul_self (FrontierCircuit.Ports.unitary _)
  calc
    _ = (operator (B.atSize n))ᴴ *
        (operator (B.atSize n) * operator (B.atSize n) * init B n) := by rw [h.twice]
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,gram,Matrix.one_mul]

theorem Realizes.joint (h : Realizes f B) (n r : ℕ) (ρ : Operator ((2^n * 2^d n)*r)) :
    extend r (operator (B.atSize n)) * (extend r (init B n) * ρ * (extend r (init B n))ᴴ) *
        (extend r (operator (B.atSize n)))ᴴ =
      extend r (init B n) * (extend r (U f n) * ρ * (extend r (U f n))ᴴ) *
        (extend r (init B n))ᴴ := by
  calc
    _ = extend r (operator (B.atSize n) * init B n) * ρ *
        (extend r (operator (B.atSize n) * init B n))ᴴ := by
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [h.exact]
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end
end OwfCommit.CircuitOracle
