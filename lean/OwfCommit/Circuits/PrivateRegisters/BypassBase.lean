import OwfCommit.Simulation.CompiledViews

/-!
# Moving untouched private memory through a reference register

The simulator works on a one-dimensional private system and produces
a label register. Returning the memory to its place preserves all entries,
including coherences between different memory indices.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction RelationExecution Matrix
open scoped ComplexOrder
noncomputable section

variable {d m r : ℕ}

/-- The private coordinate joins the original reference. -/
def sampleIndex (d r : ℕ) : (Fin d × Fin r) ≃ (Fin 1 × Fin (d*r)) where
  toFun p := (0,finProdFinEquiv p)
  invFun t := finProdFinEquiv.symm t.2
  left_inv p := finProdFinEquiv.symm_apply_apply p
  right_inv t := Prod.ext (Subsingleton.elim _ _) (finProdFinEquiv.apply_symm_apply t.2)

def front (ρ : JointOperator d r) : JointOperator 1 (d*r) :=
  ρ.submatrix (sampleIndex d r).symm (sampleIndex d r).symm

theorem front_entry (ρ : JointOperator d r) (i j : Fin d) (a b : Fin r) :
    front ρ (0,finProdFinEquiv (i,a)) (0,finProdFinEquiv (j,b)) = ρ (i,a) (j,b) := by
  change ρ ((sampleIndex d r).symm (sampleIndex d r (i,a)))
    ((sampleIndex d r).symm (sampleIndex d r (j,b))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

@[reducible] def sample {R} (X : TrueSample R) : TrueSample R where
  statement := X.statement
  witness := X.witness
  valid := X.valid
  privateDim := 1
  referenceDim := X.privateDim * X.referenceDim
  initial := front X.initial
  positive := X.positive.submatrix _
  normalized := ((sampleIndex X.privateDim X.referenceDim).symm.sum_comp
    (fun i => X.initial i i)).trans X.normalized

theorem sample_entry {R} (X : TrueSample R) (i j : Fin X.privateDim) (a b : Fin X.referenceDim) :
    (sample X).initial (0,finProdFinEquiv (i,a)) (0,finProdFinEquiv (j,b)) =
      X.initial (i,a) (j,b) :=
  front_entry X.initial i j a b

/-- Return the untouched memory to the private side, keeping the label. -/
def backIndex (d m r : ℕ) : (Fin (d*m) × Fin r) ≃ (Fin (1*m) × Fin (d*r)) where
  toFun p := (finProdFinEquiv (0,(finProdFinEquiv.symm p.1).2),
    finProdFinEquiv ((finProdFinEquiv.symm p.1).1,p.2))
  invFun t := (finProdFinEquiv ((finProdFinEquiv.symm t.2).1,(finProdFinEquiv.symm t.1).2),
    (finProdFinEquiv.symm t.2).2)
  left_inv p := by simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv t := by
    have z : (finProdFinEquiv.symm t.1).1 = 0 := Subsingleton.elim _ _
    simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply,← z]

theorem backIndex_apply (i : Fin d) (k : Fin m) (a : Fin r) :
    backIndex d m r (finProdFinEquiv (i,k),a) =
      (finProdFinEquiv (0,k),finProdFinEquiv (i,a)) := by
  simp only [backIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

def back (ρ : JointOperator (1*m) (d*r)) : JointOperator (d*m) r :=
  ρ.submatrix (backIndex d m r) (backIndex d m r)

theorem back_entry (ρ : JointOperator (1*m) (d*r))
    (i j : Fin d) (k l : Fin m) (a b : Fin r) :
    back ρ (finProdFinEquiv (i,k),a) (finProdFinEquiv (j,l),b) =
      ρ (finProdFinEquiv (0,k),finProdFinEquiv (i,a))
        (finProdFinEquiv (0,l),finProdFinEquiv (j,b)) := by
  rw [back,Matrix.submatrix_apply,backIndex_apply,backIndex_apply]

theorem back_trace (ρ : JointOperator (1*m) (d*r)) : (back ρ).trace = ρ.trace :=
  (backIndex d m r).sum_comp (fun i => ρ i i)

theorem back_positive {ρ : JointOperator (1*m) (d*r)} (h : ρ.PosSemidef) :
    (back ρ).PosSemidef := h.submatrix _

end
end OwfCommit.PrivateDimension
