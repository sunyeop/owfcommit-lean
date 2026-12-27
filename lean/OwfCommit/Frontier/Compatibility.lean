module
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary matrices under a change of indices

This compatibility lemma for the CSLib quantum modules shows that reindexing the rows and
columns of a complex matrix by the same equivalence preserves and reflects unitarity.
-/
@[expose] public section
namespace Matrix
open scoped Matrix

private theorem transport_unitary {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℂ} (e : κ ≃ ι)
    (h : U ∈ unitaryGroup ι ℂ) : U.submatrix e e ∈ unitaryGroup κ ℂ := by
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp h
  apply mem_unitaryGroup_iff.mpr
  change U.submatrix e e * (U.submatrix e e)ᴴ = 1
  rw [conjTranspose_submatrix,submatrix_mul_equiv,hu,submatrix_one_equiv]

theorem submatrix_equiv_mem_unitary {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℂ} {e : κ ≃ ι} :
    U.submatrix e e ∈ unitaryGroup κ ℂ ↔ U ∈ unitaryGroup ι ℂ := by
  refine ⟨fun h => ?_,transport_unitary e⟩
  have a := transport_unitary e.symm h
  simpa only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] using a

end Matrix
