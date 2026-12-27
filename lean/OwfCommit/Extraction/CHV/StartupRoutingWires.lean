import OwfCommit.Extraction.CHV.StartupWirePadding

/-! Relabel fixed-alphabet startup gates to pass through a middle reference register. -/
namespace OwfCommit.CHVStartupRoutingWires

open Matrix SimulatorCost TwoPhaseCommitment FiniteGateSet CHVStartupWirePadding
open scoped Classical

set_option quotPrecheck false
set_option maxHeartbeats 650000

open private OwfCommit.CHVStartupWirePadding.atWidth from OwfCommit.Extraction.CHV.StartupWirePadding

private def renameBits {q t : ℕ} (f : Fin q ≃ Fin t) : Bits q ≃ Bits t where
  toFun x i := x (f.symm i)
  invFun x i := x (f i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp] private theorem renameBits_at {q t : ℕ} (f : Fin q ≃ Fin t) (x : Bits q) (i : Fin q) :
    renameBits f x (f i) = x i := by simp [renameBits]

private theorem renameBits_update {q t : ℕ} (f : Fin q ≃ Fin t) (x : Bits q) (i : Fin q) (b : Bool) :
    Function.update (renameBits f x) (f i) b = renameBits f (Function.update x i b) := by
  funext j
  obtain ⟨k,rfl⟩ := f.surjective j
  rw [renameBits_at]
  by_cases eq : k = i
  · subst k
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (fun h => eq (f.injective h)), Function.update_of_ne eq, renameBits_at]

private theorem renameBits_spectators {q t : ℕ} (f : Fin q ≃ Fin t) (i : Fin q) (x y : Bits q) :
    (∀ j : Fin t, j ≠ f i → renameBits f x j = renameBits f y j) ↔
      ∀ j : Fin q, j ≠ i → x j = y j := by
  constructor
  · intro h j ne
    simpa only [renameBits_at] using h (f j) (fun eq => ne (f.injective eq))
  · intro h j ne
    obtain ⟨k,rfl⟩ := f.surjective j
    simpa only [renameBits_at] using h k (fun eq => ne (congrArg f eq))

/-- Map only addresses, preserving the gate kind and the order of controls. -/
def renameLocal {q t : ℕ} (f : Fin q ≃ Fin t) : Local q → Local t
  | .h a => .h (f a)
  | .t a => .t (f a)
  | .x a => .x (f a)
  | .cnot a b ab => .cnot (f a) (f b) (fun h => ab (f.injective h))
  | .toffoli a b c ab ac bc => .toffoli (f a) (f b) (f c)
      (fun h => ab (f.injective h)) (fun h => ac (f.injective h)) (fun h => bc (f.injective h))

def renameStep {q t : ℕ} (f : Fin q ≃ Fin t) (g : Step gates (2^q)) : Step gates (2^t) :=
  stepOf (renameLocal f (OwfCommit.CHVStartupWirePadding.atWidth g)) g.2

@[simp] theorem renameStep_inverse {q t : ℕ} (f : Fin q ≃ Fin t) (g : Step gates (2^q)) :
    (renameStep f g).2 = g.2 := rfl

def renameWord {q t : ℕ} (f : Fin q ≃ Fin t) (l : List (Step gates (2^q))) : List (Step gates (2^t)) :=
  l.map (renameStep f)

@[simp] theorem renameWord_length {q t : ℕ} (f : Fin q ≃ Fin t) (l : List (Step gates (2^q))) :
    (renameWord f l).length = l.length := List.length_map _

noncomputable section

private def renameBasis {q t : ℕ} (f : Fin q ≃ Fin t) : Fin (2^q) ≃ Fin (2^t) :=
  ((basis q).symm.trans (renameBits f)).trans (basis t)

private theorem renameBasis_apply {q t : ℕ} (f : Fin q ≃ Fin t) (x : Bits q) :
    renameBasis f (basis q x) = basis t (renameBits f x) := by
  simp [renameBasis]

private theorem renameLocal_entry {q t : ℕ} (f : Fin q ≃ Fin t) (g : Local q) (x y : Bits q) :
    (renameLocal f g).denote.val (basis t (renameBits f x)) (basis t (renameBits f y)) =
      g.denote.val (basis q x) (basis q y) := by
  cases g with
  | h i =>
    simp only [renameLocal, Local.denote, h_entry, Subtype.forall, renameBits_spectators, renameBits_at]
  | t i =>
    simp only [renameLocal, Local.denote, t_entry, tFactor, (renameBits f).injective.eq_iff, renameBits_at]
  | x i =>
    simp only [renameLocal, x_entry, renameBits_at, renameBits_update, (renameBits f).injective.eq_iff]
  | cnot c i ci =>
    simp only [renameLocal, cnot_entry, renameBits_at, renameBits_update, (renameBits f).injective.eq_iff]
  | toffoli a b i ab ai bi =>
    simp only [renameLocal, toffoli_entry, renameBits_at, renameBits_update, (renameBits f).injective.eq_iff]

private theorem renameStep_entry {q t : ℕ} (f : Fin q ≃ Fin t) (g : Step gates (2^q)) (i j : Fin (2^q)) :
    step (renameStep f g) (renameBasis f i) (renameBasis f j) = step g i j := by
  obtain ⟨⟨w,dim,g⟩,inverse⟩ := g
  have same : w = q := Nat.pow_right_injective Nat.one_lt_two dim
  subst w
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  obtain ⟨y,rfl⟩ := (basis q).surjective j
  change step (stepOf (renameLocal f g) inverse) _ _ = step (stepOf g inverse) _ _
  cases inverse
  · simp only [step_forward, renameBasis_apply, renameLocal_entry]
  · simp only [step_inverse, Matrix.conjTranspose_apply, renameBasis_apply, renameLocal_entry]

private theorem renameStep_matrix {q t : ℕ} (f : Fin q ≃ Fin t) (g : Step gates (2^q)) :
    step (renameStep f g) = (step g).submatrix (renameBasis f).symm (renameBasis f).symm := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (renameBasis f).surjective i
  obtain ⟨b,rfl⟩ := (renameBasis f).surjective j
  simp only [renameStep_entry, Matrix.submatrix_apply, Equiv.symm_apply_apply]

private theorem run_rename {q t : ℕ} (f : Fin q ≃ Fin t) (l : List (Step gates (2^q))) :
    run (renameWord f l) = (run l).submatrix (renameBasis f).symm (renameBasis f).symm := by
  induction l with
  | nil => exact (Matrix.submatrix_one_equiv (renameBasis f).symm).symm
  | cons g l ih =>
    change run (renameWord f l) * step (renameStep f g) =
      (run l * step g).submatrix (renameBasis f).symm (renameBasis f).symm
    rw [ih, renameStep_matrix, Matrix.submatrix_mul_equiv]

private theorem run_rename_entry {q t : ℕ} (f : Fin q ≃ Fin t) (l : List (Step gates (2^q)))
    (i j : Fin (2^q)) :
    run (renameWord f l) (renameBasis f i) (renameBasis f j) = run l i j := by
  simp only [run_rename, Matrix.submatrix_apply, Equiv.symm_apply_apply]

end

private def wireParts (p e r : ℕ) : Fin ((p+e)+r) ≃ Fin p ⊕ (Fin e ⊕ Fin r) :=
  (finSumFinEquiv (m := p+e) (n := r)).symm.trans
    ((Equiv.sumCongr (finSumFinEquiv (m := p) (n := e)).symm (Equiv.refl _)).trans
      (Equiv.sumAssoc (Fin p) (Fin e) (Fin r)))

private theorem wireParts_data (p e r : ℕ) (i : Fin p) :
    wireParts p e r (Fin.castAdd r (Fin.castAdd e i)) = .inl i := by
  change wireParts p e r (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) = _
  simp [wireParts]

private theorem wireParts_work (p e r : ℕ) (i : Fin e) :
    wireParts p e r (Fin.castAdd r (Fin.natAdd p i)) = .inr (.inl i) := by
  change wireParts p e r (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))) = _
  simp [wireParts]

private theorem wireParts_ref (p e r : ℕ) (i : Fin r) :
    wireParts p e r (Fin.natAdd (p+e) i) = .inr (.inr i) := by
  change wireParts p e r (finSumFinEquiv (.inr i)) = _
  simp [wireParts]

/-- Index equivalence from `data | work | reference` to `data | reference | work`. -/
def wireRoute (p r e : ℕ) : Fin ((p+e)+r) ≃ Fin ((p+r)+e) :=
  ((wireParts p e r).trans (Equiv.sumCongr (Equiv.refl (Fin p)) (Equiv.sumComm (Fin e) (Fin r)))).trans
    (wireParts p r e).symm

@[simp] theorem wireRoute_data (p r e : ℕ) (i : Fin p) :
    wireRoute p r e (Fin.castAdd r (Fin.castAdd e i)) = Fin.castAdd e (Fin.castAdd r i) := by
  apply (wireParts p r e).injective
  simp [wireRoute, wireParts_data]

@[simp] theorem wireRoute_work (p r e : ℕ) (i : Fin e) :
    wireRoute p r e (Fin.castAdd r (Fin.natAdd p i)) = Fin.natAdd (p+r) i := by
  apply (wireParts p r e).injective
  simp [wireRoute, wireParts_work, wireParts_ref]

@[simp] theorem wireRoute_ref (p r e : ℕ) (i : Fin r) :
    wireRoute p r e (Fin.natAdd (p+e) i) = Fin.castAdd e (Fin.natAdd p i) := by
  apply (wireParts p r e).injective
  simp [wireRoute, wireParts_work, wireParts_ref]

private theorem routed_bits (p r e : ℕ) (a : Bits p) (u : Bits r) (w : Bits e) :
    renameBits (wireRoute p r e) (Fin.append (Fin.append a w) u) = Fin.append (Fin.append a u) w := by
  funext i
  obtain ⟨j,rfl⟩ := (wireRoute p r e).surjective i
  rw [renameBits_at]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [wireRoute_data, Fin.append_left]
    · simp only [wireRoute_work, Fin.append_left, Fin.append_right]
  · simp only [wireRoute_ref, Fin.append_left, Fin.append_right]

/-- A data/work gate word acts on the same wires across a reference register. -/
def routeWord (p r e : ℕ) (l : List (Step gates (2^(p+e)))) : List (Step gates (2^((p+r)+e))) :=
  renameWord (wireRoute p r e) (padWord r l)

@[simp] theorem routeWord_length (p r e : ℕ) (l : List (Step gates (2^(p+e)))) :
    (routeWord p r e l).length = l.length := by simp [routeWord]

noncomputable section

def routeBasis (p r e : ℕ) : Fin (2^((p+e)+r)) ≃ Fin (2^((p+r)+e)) :=
  renameBasis (wireRoute p r e)

theorem routeBasis_apply (p r e : ℕ) (a : Fin (2^p)) (u : Fin (2^r)) (w : Fin (2^e)) :
    routeBasis p r e (pairBasis (p+e) r (pairBasis p e (a,w),u)) =
      pairBasis (p+r) e (pairBasis p r (a,u),w) := by
  simp only [routeBasis, pairBasis_apply, Equiv.symm_apply_apply, renameBasis_apply, routed_bits]

/-- Every matrix entry agrees with the original execution tensored with identity on reference. -/
theorem run_route_entry (p r e : ℕ) (l : List (Step gates (2^(p+e))))
    (a a' : Fin (2^p)) (u u' : Fin (2^r)) (w w' : Fin (2^e)) :
    run (routeWord p r e l) (pairBasis (p+r) e (pairBasis p r (a,u),w))
      (pairBasis (p+r) e (pairBasis p r (a',u'),w')) =
      if u = u' then run l (pairBasis p e (a,w)) (pairBasis p e (a',w')) else 0 := by
  rw [← routeBasis_apply p r e a u w, ← routeBasis_apply p r e a' u' w']
  exact (run_rename_entry (wireRoute p r e) (padWord r l) _ _).trans
    (run_pad_entry r l _ _ u u')

end
end OwfCommit.CHVStartupRoutingWires
