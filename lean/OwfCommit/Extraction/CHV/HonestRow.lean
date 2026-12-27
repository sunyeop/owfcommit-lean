import OwfCommit.Extraction.CHV.FullSpaceNode

/-! Equality of the honest row on every public event and arbitrary
entangled input. Incorrect row tags and the blank output have zero
operator mass; all current tags are summed over their native Kraus paths. -/
namespace OwfCommit.CHVHonestRow
open ClassicalInteraction Matrix HeavyParentInstrument CHVFullSpaceNode
open scoped Classical
noncomputable section

open private OwfCommit.CHVFullSpaceNode.workspaceIndex from OwfCommit.Extraction.CHV.FullSpaceNode

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

def report (h : Bits w) (s : Workspace P) : Option (Bool × Q) :=
  (liveControl P h s).map fun q => (binary P s,q)

theorem report_current (h : Bits w) (p : (P h).Path) (j : Fin ((P h).instrument.rank p)) :
    report P h (some ⟨h,p,j⟩) = (P h).report p := by
  simp only [report,liveControl_current,binary,CHVQueryExecution.outcome]
  cases (P h).report p with
  | none => rfl
  | some a => rfl

private theorem invalid_zero (h : Bits w) (s : Workspace P)
    (invalid : ∀ i j, (gate P h * initRegister P) (basis P i s) j = 0)
    {r : ℕ} (ρ : JointOperator d r) : (finishRow P (rows P h)).instrument.branch s ρ = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  change (extendReference d r ((finishRow P (rows P h)).instrument.kraus s u) * ρ *
    (extendReference d r ((finishRow P (rows P h)).instrument.kraus s u))ᴴ) = 0
  have zero : (finishRow P (rows P h)).instrument.kraus s u = 0 := by
    change Fin (1*workspaceDim P) at u
    obtain ⟨⟨z,t⟩,rfl⟩ := finProdFinEquiv.surjective u
    have hz : z = 0 := Subsingleton.elim _ _
    subst z
    obtain ⟨t,rfl⟩ := (OwfCommit.CHVFullSpaceNode.workspaceIndex P).surjective t
    refine (honest_traced_kraus P h s t).trans ?_
    split_ifs with eq
    · subst t
      ext i j
      exact invalid i j
    · rfl
  rw [zero]
  simp

theorem blank_zero (h : Bits w) {r : ℕ} (ρ : JointOperator d r) :
    (finishRow P (rows P h)).instrument.branch none ρ = 0 :=
  invalid_zero P h none (fun i j => initializedEntry P h i j none) ρ

theorem foreign_zero (h g : Bits w) (different : g ≠ h)
    (p : (P g).Path) (j : Fin ((P g).instrument.rank p)) {r : ℕ} (ρ : JointOperator d r) :
    (finishRow P (rows P h)).instrument.branch (some ⟨g,p,j⟩) ρ = 0 :=
  invalid_zero P h _ (fun i k => initializedForeign P h g different i k ⟨p,j⟩) ρ

theorem event (h : Bits w) (test : Option (Bool × Q) → Bool) {r : ℕ} (ρ : JointOperator d r) :
    (∑ s : Workspace P, if test (report P h s) then (finishRow P (rows P h)).instrument.branch s ρ else 0) =
      ∑ p, if test ((P h).report p) then (P h).instrument.branch p ρ else 0 := by
  rw [Fintype.sum_option,blank_zero,ite_self,zero_add,Fintype.sum_sigma]
  rw [Finset.sum_eq_single h]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    simp only [report_current,honest_current_branch]
    cases test ((P h).report p) <;> simp [ClassicalInteraction.Instrument.branch]
  · intro g _ diff
    rw [Fintype.sum_sigma]
    simp [foreign_zero P h g diff]
  · simp

end
end OwfCommit.CHVHonestRow
