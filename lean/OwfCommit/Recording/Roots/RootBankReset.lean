import OwfCommit.Recording.HeavySources.PhysicalRoot

/-! A fresh work register is allocated after the root preparation. The
old contents of the private trial slots are traced out. The sender,
reference and classical root outcome are kept. -/
namespace OwfCommit.RootBankReset

open Matrix ClassicalInteraction RecorderInstrument SourceRootReadout HeavyWorkspaceSender RetainedWorkspace
open scoped Classical
noncomputable section

open private OwfCommit.RecorderInstrument.keepLabel OwfCommit.RecorderInstrument.keepLabel_at from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.HeavyReachableWindow.unit_injective from OwfCommit.Recording.HeavySources.ReachableWindow
open private OwfCommit.HeavyWorkspaceSender.Layout.left_entry from OwfCommit.Recording.HeavySources.WorkspaceSender

section Clear
variable {w s : ℕ} (L : Layout w s) (v : Fin w)

private def clearSmall : Instrument Unit w where
  rank _ := w
  kraus _ k := Matrix.single v k 1
  complete := by
    simp only [Fintype.sum_unique,Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,mul_one,
      Matrix.sum_single_one]

private def clear := instrument L (clearSmall v)

private theorem leftBlock (k a : Fin w) (u : Fin s) (ρ : Operator L.dim) (j : Fin L.dim) :
    (L.extend L (Matrix.single v k (1 : ℂ)) * ρ) (L.coordinates.symm (a,u)) j =
      if a = v then ρ (L.coordinates.symm (k,u)) j else 0 := by
  rw [OwfCommit.HeavyWorkspaceSender.Layout.left_entry]
  by_cases h : a = v
  · subst a
    simp [Matrix.single]
  · simp [Matrix.single,h,Ne.symm h]

private theorem block (k a b : Fin w) (u u' : Fin s) (ρ : Operator L.dim) :
    let K := L.extend L (Matrix.single v k (1 : ℂ))
    (K * ρ * Kᴴ) (L.coordinates.symm (a,u)) (L.coordinates.symm (b,u')) =
      if a = v ∧ b = v then ρ (L.coordinates.symm (k,u)) (L.coordinates.symm (k,u')) else 0 := by
  dsimp only
  rw [Matrix.mul_apply,← L.coordinates.symm.sum_comp,Fintype.sum_prod_type]
  simp only [leftBlock,Matrix.conjTranspose_apply,Layout.extend_entry]
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha,hb,eq_comm (a := v) (b := b),Matrix.single,apply_ite (starRingEnd ℂ),mul_ite]

private theorem clear_entry (a b : Fin w) (u u' : Fin s) (ρ : Operator L.dim) :
    branchOperator (clear L v) () ρ (L.coordinates.symm (a,u)) (L.coordinates.symm (b,u')) =
      if a = v ∧ b = v then ∑ k : Fin w, ρ (L.coordinates.symm (k,u)) (L.coordinates.symm (k,u')) else 0 := by
  unfold branchOperator
  rw [Matrix.sum_apply]
  change (∑ k : Fin w, (L.extend L (Matrix.single v k 1) * ρ * (L.extend L (Matrix.single v k 1))ᴴ)
    (L.coordinates.symm (a,u)) (L.coordinates.symm (b,u'))) = _
  simp only [block]
  split <;> simp_all

end Clear

variable {X Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ} (J : Instrument X d) (slots ref : ℕ)
private abbrev Slots := Fin slots → Work J
private abbrev Kept := Fin d × Fin ref
private abbrev V := Fintype.equivFin (Slots J slots)
private abbrev U := Fintype.equivFin (Kept (d := d) ref)
private abbrev pack := Fintype.equivFin (Register J slots ref)
private abbrev zeros : Slots J slots := fun _ => InstrumentDilation.blank J

private def coords : Register J slots ref ≃ Slots J slots × Kept (d := d) ref where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def splitLayout : Layout (Fintype.card (Slots J slots)) (Fintype.card (Kept (d := d) ref)) :=
  ⟨dim J slots ref, (pack J slots ref).symm.trans ((coords J slots ref).trans
    (Equiv.prodCongr (V J slots) (U (d := d) ref)))⟩

private theorem unpack (a : Slots J slots) (u : Kept (d := d) ref) :
    (splitLayout J slots ref).coordinates.symm (V J slots a,U ref u) = pack J slots ref (u.1,a,u.2) := by
  change pack J slots ref (((U ref).symm (U ref u)).1,(V J slots).symm (V J slots a),((U ref).symm (U ref u)).2) = _
  simp only [Equiv.symm_apply_apply]

/-- Reset just the trial slots by tracing them out and supplying blank ones. -/
def reset : Instrument Unit (dim J slots ref) := clear (splitLayout J slots ref) (V J slots (zeros J slots))

set_option backward.isDefEq.respectTransparency false in
/-- Matrix entries on every pair of distinct sender/reference basis vectors
are retained along with their correlations. -/
theorem reset_entry (p q : Register J slots ref) (ρ : Operator (dim J slots ref)) :
    branchOperator (reset J slots ref) () ρ (pack J slots ref p) (pack J slots ref q) =
      if p.2.1 = zeros J slots ∧ q.2.1 = zeros J slots then
        ∑ t : Slots J slots, ρ (pack J slots ref (p.1,t,p.2.2)) (pack J slots ref (q.1,t,q.2.2)) else 0 := by
  obtain ⟨a,v,u⟩ := p
  obtain ⟨b,y,z⟩ := q
  have h := clear_entry (splitLayout J slots ref) (V J slots (zeros J slots)) (V J slots v) (V J slots y)
    (U ref (a,u)) (U ref (b,z)) ρ
  rw [← (V J slots).sum_comp] at h
  simp only [unpack,Equiv.apply_eq_iff_eq] at h
  exact h

/-- The complete sender/reference marginal survives even if the old
workspace was entangled with both registers. -/
theorem marginal (ρ : Operator (dim J slots ref)) (a b : Fin d) (u v : Fin ref) :
    (∑ t : Slots J slots, branchOperator (reset J slots ref) () ρ
      (pack J slots ref (a,t,u)) (pack J slots ref (b,t,v))) =
      ∑ t : Slots J slots, ρ (pack J slots ref (a,t,u)) (pack J slots ref (b,t,v)) := by
  simp [reset_entry]

theorem reset_window (ρ : Operator (dim J slots ref)) :
    HeavyPhysicalRoot.Window J slots ref 0 (branchOperator (reset J slots ref) () ρ) := by
  intro j _ p q off
  rw [reset_entry]
  apply ite_eq_right
  rintro ⟨hp,hq⟩
  rcases off with h | h
  · exact h (congrFun hp j)
  · exact h (congrFun hq j)

/-- Keep the root's classical label and reset only its private trial
workspace after preparation, before the first estimate. -/
def afterRoot (A : Instrument Ω (dim J slots ref)) : Instrument Ω (dim J slots ref) :=
  OwfCommit.RecorderInstrument.keepLabel A fun _ => reset J slots ref

theorem afterRoot_branch (A : Instrument Ω (dim J slots ref)) (ω : Ω) (ρ : Operator (dim J slots ref)) :
    branchOperator (afterRoot J slots ref A) ω ρ =
      branchOperator (reset J slots ref) () (branchOperator A ω ρ) := by
  apply OwfCommit.HeavyReachableWindow.unit_injective
  simp only [← unitReference_branch, afterRoot,OwfCommit.RecorderInstrument.keepLabel_at]

theorem afterRoot_window (A : Instrument Ω (dim J slots ref)) (ω : Ω) (ρ : Operator (dim J slots ref)) :
    HeavyPhysicalRoot.Window J slots ref 0 (branchOperator (afterRoot J slots ref A) ω ρ) := by
  rw [afterRoot_branch]
  exact reset_window J slots ref _

end
end OwfCommit.RootBankReset
