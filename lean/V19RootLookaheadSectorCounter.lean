import V19CommonRootReachSource

/-! Initialized unitary columns and sector-local Kraus operators do not
determine the post-uncompute coarse branch on the full dilated space. -/
namespace OwfCommit.V19RootLookaheadSectorCounter

open ClassicalInteraction InstrumentDilation Matrix
open scoped Matrix
noncomputable section

private def amplitude (b : Bool) : ℂ := if b then 4/5 else 3/5

/-- A biased coin acting by scalar Kraus maps on a protected bit. -/
def coin : Instrument Bool 2 where
  rank _ := 1
  kraus b _ := amplitude b • (1 : Operator 2)
  complete := by
    rw [Fintype.sum_bool]
    simp only [Fintype.sum_unique, amplitude, Bool.false_eq_true, ite_false, ite_true,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← add_smul]
    norm_num

private theorem coin_kraus (b : Bool) (k : Fin (coin.rank b)) :
    coin.kraus b k = amplitude b • (1 : Operator 2) := rfl

private def recordIndex (b : Bool) : Fin (coin.rank b) := ⟨0, Nat.zero_lt_succ 0⟩

private def record (b : Bool) : Record coin := some ⟨b, recordIndex b⟩

private def records : Fin 3 ≃ Record coin where
  toFun r := if r = 0 then none else if r = 1 then record false else record true
  invFun
    | none => 0
    | some ⟨b,_⟩ => if b then 2 else 1
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    rintro (_ | ⟨b,j⟩)
    · rfl
    · have : j = recordIndex b := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt))
      subst j
      cases b <;> rfl

/-- Order the workspace as blank, false, true for each protected bit. -/
private def order : Fin 6 ≃ Fin (2 * workspace coin) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) records).trans (coordinate coin))

private theorem order_at (x : Fin 2) (r : Fin 3) :
    order (finProdFinEquiv (x,r)) = coordinate coin (x, records r) := by
  simp [order]

private def completion : Operator 6 := Matrix.of
  ![![0, 4/5, 0, 0, -(3/5), 0],
    ![3/5, -(12/25), 0, 0, -(16/25), 0],
    ![4/5, 9/25, 0, 0, 12/25, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, -(4/5), 3/5, 0, 0],
    ![0, 0, 3/5, 4/5, 0, 0]]

private theorem completion_unitary : completionᴴ * completion = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [completion, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_succ, map_ofNat]

private def implemented : Matrix.unitaryGroup (Fin (2 * workspace coin)) ℂ :=
  ⟨completion.submatrix order.symm order.symm, Matrix.mem_unitaryGroup_iff'.mpr (by
    change (completion.submatrix order.symm order.symm)ᴴ * completion.submatrix order.symm order.symm = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, completion_unitary,
      Matrix.submatrix_one_equiv])⟩

private theorem initialized : (implemented : Operator (2 * workspace coin)) * V19TrialDilation.init coin =
    embed coin := by
  ext i j : 1
  obtain ⟨⟨x,r⟩,rfl⟩ := (coordinate coin).surjective i
  obtain ⟨r,rfl⟩ := records.surjective r
  have embedColumn : ((implemented : Operator (2 * workspace coin)) * V19TrialDilation.init coin)
      (coordinate coin (x, records r)) j =
      (implemented : Operator (2 * workspace coin)) (coordinate coin (x, records r)) (coordinate coin (j,none)) := by
    change (∑ u, (implemented : Operator (2 * workspace coin)) (coordinate coin (x, records r)) u *
      (if u = coordinate coin (j,none) then (1 : ℂ) else 0)) = _
    simp [mul_ite]
  rw [embedColumn, embed_coordinate]
  have column : coordinate coin (j, none) = order (finProdFinEquiv (j, (0 : Fin 3))) :=
    (order_at j 0).symm
  rw [column, ← order_at x r]
  change completion (order.symm (order _)) (order.symm (order _)) = _
  simp only [Equiv.symm_apply_apply]
  fin_cases x <;> fin_cases r <;> fin_cases j <;>
    norm_num [finProdFinEquiv, completion, records, record, coin_kraus, amplitude, Matrix.smul_apply,
      Matrix.one_apply]

private def selected : Operator 6 :=
  Matrix.diagonal fun i => if i = 2 ∨ i = 5 then 1 else 0

/-- The protected bit is blank at zero, independently of the source workspace. -/
def blankSector (i : Fin (2 * workspace coin)) : Prop :=
  ((coordinate coin).symm i).1 = 0

private theorem flag_in_order :
    (V19TrialDilation.projector coin id).submatrix order order = selected := by
  ext i j : 1
  rw [Matrix.submatrix_apply]
  by_cases eq : i = j
  · subst j
    obtain ⟨⟨x,r⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6).surjective i
    rw [order_at]
    fin_cases x <;> fin_cases r <;>
      norm_num [V19TrialDilation.projector, EdgeDephasing.selectionProjector, V19TrialDilation.readLabel,
        finProdFinEquiv, records, selected, record]
  · simp [V19TrialDilation.projector, EdgeDephasing.selectionProjector, selected,
      Matrix.diagonal_apply_ne, order.injective.ne eq, eq]

private theorem reverse_entry :
    (completionᴴ * selected * completion) (4 : Fin 6) (0 : Fin 6) = 48/125 := by
  norm_num [completion, selected, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_succ, map_ofNat]

/-- The real coarse projector of this coherently recorded scalar coin
leaks out of the protected blank sector after reversal, even from an
initialized source workspace. The counterexample chooses a specific
admissible completion of the exact `V19TrialDilation` initialization. -/
theorem admissible_completion_entry :
    ∃ U : Matrix.unitaryGroup (Fin (2 * workspace coin)) ℂ,
      (U : Operator _) * V19TrialDilation.init coin = embed coin ∧
      (((U : Operator (2 * workspace coin))ᴴ * V19TrialDilation.projector coin id *
        (U : Operator (2 * workspace coin)))
        (order 4) (coordinate coin (0, none))) = 48/125 := by
  refine ⟨implemented,initialized,?_⟩
  have matrixInOrder : Matrix.submatrix ((implemented : Operator (2 * workspace coin))ᴴ *
      V19TrialDilation.projector coin id * (implemented : Operator (2 * workspace coin)))
      order order = completionᴴ * selected * completion := by
    rw [← Matrix.submatrix_mul_equiv _ _ order order order,
      ← Matrix.submatrix_mul_equiv _ _ order order order, ← Matrix.conjTranspose_submatrix,
      flag_in_order]
    simp [implemented, Matrix.submatrix_submatrix]
  have first : order 0 = coordinate coin (0, none) := rfl
  simpa only [Matrix.submatrix_apply, first] using
    (congrFun (congrFun matrixInOrder 4) 0).trans reverse_entry

/-- The selected coarse effect is scalar on the input and the initialized
read has the exact original Kraus columns. Nevertheless the pulled
projector can move support out of the protected blank sector. -/
theorem admissible_completion_leaks :
    V19TrialDilation.effect coin true = (16/25 : ℂ) • (1 : Operator 2) ∧
    ∃ U : Matrix.unitaryGroup (Fin (2 * workspace coin)) ℂ,
      (U : Operator (2 * workspace coin)) * V19TrialDilation.init coin = embed coin ∧
      ¬ V19CommonRootReachSource.NoLeak blankSector ((U : Operator (2 * workspace coin))ᴴ *
        V19TrialDilation.projector coin id * (U : Operator (2 * workspace coin))) := by
  constructor
  · simp only [V19TrialDilation.effect, coin_kraus, amplitude, ite_true,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num [coin]
  · obtain ⟨U,column,entry⟩ := admissible_completion_entry
    refine ⟨U,column,fun keep => ?_⟩
    have outside : ¬ blankSector (order 4) := by
      rw [show (4 : Fin 6) = finProdFinEquiv ((1 : Fin 2), (1 : Fin 3)) from rfl, order_at]
      simp [blankSector]
    have inside : blankSector (coordinate coin (0,none)) := by
      simp [blankSector]
    exact (by norm_num : (48/125 : ℂ) ≠ 0) (entry.symm.trans (keep _ _ outside inside))

end
end OwfCommit.V19RootLookaheadSectorCounter
