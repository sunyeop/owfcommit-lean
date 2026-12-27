import OwfCommit.Extraction.PivotCircuit.BanksMatrix

/-! The full workspace isometry keeps the exact reports. The canonical
reflection formula then fixes the extension even on dirty inputs. -/
namespace OwfCommit.PivotCircuitBanksGate

open Matrix ClassicalInteraction HeavyParentInstrument
open CHVFullSpaceNode PivotCircuitBanksMatrix
open CHVQueryExecution (Sender origin)
open CHVQueryReflection (columns)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

open private OwfCommit.CHVQueryExecution.includeBasis from OwfCommit.Extraction.CHV.QueryExecution

variable {d D w s : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
    {T : Bits w → Program (Option (Bool × Q)) D} {e : Fin d × Fin s ≃ Fin D}

local instance (w : ℕ) : DecidableEq (Bits w) := Classical.decEq _

structure Rows (P : Bits w → Program (Option (Bool × Q)) d)
    (T : Bits w → Program (Option (Bool × Q)) D) (e : Fin d × Fin s ≃ Fin D) where
  slot : Workspace P ≃ Workspace T
  blank : slot none = none
  bit : ∀ x, binary T (slot x) = binary P x
  ctl : ∀ h x, liveControl T h (slot x) = liveControl P h x
  column : ∀ (h : Bits w) (i j : Fin d) (x : Workspace P) (a b : Fin s),
    (gate T h * initRegister T) (basis T (e (i,a)) (slot x)) (e (j,b)) =
      if a = b then (gate P h * initRegister P) (basis P i x) j else 0

namespace Rows

variable (R : Rows P T e)

def coord : (Sender P) × Fin s ≃ Sender T where
  toFun x := (e (x.1.1,x.2),R.slot x.1.2)
  invFun x := (((e.symm x.1).1,R.slot.symm x.2),(e.symm x.1).2)
  left_inv _ := by simp
  right_inv _ := by simp

def full : Fin (dim P) × Fin s ≃ Fin (dim T) :=
  ((Equiv.prodCongr (layout P).symm (Equiv.refl _)).trans R.coord).trans (layout T)

theorem at_basis (i : Fin d) (x : Workspace P) (a : Fin s) :
    R.full (basis P i x,a) = basis T (e (i,a)) (R.slot x) := by
  simp only [full,basis,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.symm_apply_apply,
    Equiv.refl_apply]
  rfl

theorem zeroes : Copies R.coord e (origin P) (origin T) := by
  rintro ⟨i,x⟩ j a b
  have blank : R.slot x = none ↔ x = none := by
    rw [← R.blank,R.slot.injective.eq_iff]
  by_cases h : a = b <;>
    simp [origin,OwfCommit.CHVQueryExecution.includeBasis,coord,blank,h]

theorem active (h : Bits w) : Copies R.coord e (columns P h) (columns T h) := by
  rintro ⟨i,x⟩ j a b
  have entry := R.column h i j x a b
  simp only [gate_initialized,Matrix.submatrix_apply,basis,Equiv.symm_apply_apply,id] at entry
  exact entry

theorem query (h : Bits w) :
    Copies R.coord R.coord (CHVQueryExecution.gate P h) (CHVQueryExecution.gate T h) := by
  rw [CHVQueryReflection.gate_eq,CHVQueryReflection.gate_eq]
  have H := R.zeroes.sub (R.active h)
  exact Copies.one.sub (H.mul H.adj)

theorem gate_copies (h : Bits w) : Copies R.full R.full (gate P h) (gate T h) := by
  intro i j a b
  simp only [gate,full,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.symm_apply_apply,Equiv.refl_apply]
  exact R.query h _ _ _ _

theorem init : Copies R.full e (initRegister P) (initRegister T) := by
  intro i j a b
  simp only [initRegister,full,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.symm_apply_apply,Equiv.refl_apply,id]
  exact R.zeroes _ _ _ _

theorem binary_copies (v : Bool) :
    Copies R.full R.full (binaryProjector P v) (binaryProjector T v) := by
  intro i j a b
  have test (a : Fin s) : binary T ((layout T).symm (R.full (i,a))).2 =
      binary P ((layout P).symm i).2 := by
    simp only [full,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.symm_apply_apply]
    exact R.bit _
  by_cases h : a = b <;>
    simp [binaryProjector,Matrix.diagonal_apply,R.full.injective.eq_iff,test,h]

end Rows
end
end OwfCommit.PivotCircuitBanksGate
