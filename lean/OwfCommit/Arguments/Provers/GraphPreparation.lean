import OwfCommit.Arguments.Provers.OpeningAttack
import OwfCommit.Recording.HeavySources.OpeningMap

/-! Physical preparation of the branch states in the canonical graph
opening test, on the common response register of CircuitSoundness. -/
namespace OwfCommit.NPGraphPreparation

open Matrix HamiltonianProtocol EdgeDephasing ResponseMeasurement CircuitSoundness RecordedConflict
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option backward.isDefEq.respectTransparency false

section BasisMeasurement

variable {d : ℕ} {A : Type} [Fintype A] [DecidableEq A] (record : Fin d → A) (keep : Fin d → Bool)

private theorem projected_sum (ρ : Operator d) (i j : Fin d) :
    (∑ a, selection (fun x => keep x && decide (record x = a)) ρ i j) =
      if keep i && keep j && decide (record i = record j) then ρ i j else 0 := by
  rw [Finset.sum_eq_single_of_mem (record i) (Finset.mem_univ _)]
  · by_cases same : record i = record j
    · simp [selection,same]
    · simp [selection,same,Ne.symm same]
  · intro a _ different
    simp [selection,Ne.symm different]

private theorem projector_selfAdjoint (p : Fin d → Bool) : (selectionProjector p)ᴴ = selectionProjector p := by
  rw [selectionProjector, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  cases hi : p i <;> simp [hi]

private theorem projector_square (p : Fin d → Bool) : selectionProjector p * selectionProjector p = selectionProjector p := by
  rw [selectionProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases p i <;> simp

private theorem projector_le_one (p : Fin d → Bool) : (1 - selectionProjector p).PosSemidef := by
  rw [selectionProjector, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro i
  cases p i <;> simp

end BasisMeasurement

private theorem scaled_conjugation {d e : ℕ} (a : ℝ) (K : Matrix (Fin e) (Fin d) ℂ) (ρ : Operator d) :
    (a • K) * ρ * (a • K)ᴴ = (a * a) • (K * ρ * Kᴴ) := by
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem scaled_gram {d e : ℕ} (a : ℝ) (K : Matrix (Fin e) (Fin d) ℂ) :
    (a • K)ᴴ * (a • K) = (a * a) • (Kᴴ * K) := by
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

section Coherent

variable {P : BitProtocol} {n d M : ℕ} (Q : Round P n d M)

private theorem complete_prefix {j : ℕ} (i k : Fin d) :
    (∀ e : Fin (j+1), Q.accepted.stepLabel e.val i = Q.accepted.stepLabel e.val k) ↔
      (∀ e : Fin j, Q.accepted.stepLabel e.val i = Q.accepted.stepLabel e.val k) ∧
        Q.accepted.stepLabel j i = Q.accepted.stepLabel j k := by
  constructor
  · intro h
    exact ⟨fun e => h e.castSucc, h (Fin.last j)⟩
  · rintro ⟨earlier,current⟩ e
    exact Fin.lastCases current earlier e

private theorem hybrid_entry (j : ℕ) (i k : Fin d) :
    Q.accepted.hybridState j i k =
      if ∀ e : Fin j, Q.accepted.stepLabel e.val i = Q.accepted.stepLabel e.val k then Q.accepted.state i k else 0 := by
  induction j with
  | zero => simp [AcceptedData.hybridState]
  | succ j ih =>
    simp only [AcceptedData.hybridState, XorHybrid.dephase, ih, complete_prefix]
    split_ifs <;> simp_all

private def earlier (e : Fin M) (i : Fin d) : Fin e.val → Bool := fun j => Q.accepted.stepLabel j.val i

private def eligible (e : Fin M) (i : Fin d) : Bool :=
  (Q.layout false).flag P n false i && Q.accepted.labels.present e i

/-- Measure earlier opening bits and select the accepted full response
with a genuine opening at the selected edge. -/
def coherentKraus (e : Fin M) (past : Fin e.val → Bool) : Operator d :=
  selectionProjector (fun i => eligible Q e i && decide (earlier Q e i = past))

theorem coherent_state (e : Fin M) :
    (∑ past, coherentKraus Q e past * Q.density * (coherentKraus Q e past)ᴴ) =
      (Q.accepted.coherent e).state := by
  ext i j : 1
  simp only [coherentKraus, ← selection_eq_conjugation, Matrix.sum_apply]
  refine (projected_sum (earlier Q e) (eligible Q e) Q.density i j).trans ?_
  change (if eligible Q e i && eligible Q e j && decide (earlier Q e i = earlier Q e j) then Q.density i j else 0) =
    selection (Q.accepted.labels.present e) (Q.accepted.hybridState e.val) i j
  have same : earlier Q e i = earlier Q e j ↔
      ∀ a : Fin e.val, Q.accepted.stepLabel a.val i = Q.accepted.stepLabel a.val j := funext_iff
  simp only [selection, hybrid_entry, ← same]
  rw [show Q.accepted.state = selection ((Q.layout false).flag P n false) Q.density from rfl]
  by_cases eq : earlier Q e i = earlier Q e j <;>
    cases hi : Q.accepted.labels.present e i <;> cases hj : Q.accepted.labels.present e j <;>
      simp [eligible, selection, eq, hi, hj]

private theorem coherent_gram (e : Fin M) :
    (∑ past, (coherentKraus Q e past)ᴴ * coherentKraus Q e past) = selectionProjector (eligible Q e) := by
  have term (past : Fin e.val → Bool) : (coherentKraus Q e past)ᴴ * coherentKraus Q e past =
      selection (fun i => eligible Q e i && decide (earlier Q e i = past)) (1 : Operator d) := by
    unfold coherentKraus
    rw [selection_eq_conjugation, projector_selfAdjoint, Matrix.mul_one]
  ext i j : 1
  simp only [term, Matrix.sum_apply]
  refine (projected_sum (earlier Q e) (eligible Q e) 1 i j).trans ?_
  by_cases same : i = j
  · subst j
    cases hi : eligible Q e i <;> simp [selectionProjector,hi]
  · simp [selectionProjector, Matrix.diagonal_apply_ne _ same, Matrix.one_apply_ne same]

end Coherent

section Recorded

open private OwfCommit.CircuitSoundness.Length.controlledTest from OwfCommit.Arguments.Soundness.CircuitSoundness
open private OwfCommit.RecordedConflict.ControlProgram.coord from OwfCommit.Recording.RecordedConflict

set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {P : BitProtocol} {n M : ℕ} (L : Length P n M)

local notation "B" => L.registers.blocks
local notation "Q" => L.round
local notation "prog[" e "," k "]" => (L.publicRecords e).program k
local notation "key[" k "]" => (B).publicIndex k
local notation "test[" e "," k "]" => OwfCommit.CircuitSoundness.Length.controlledTest L e k

private def keyMatch (k : (B).PublicKey) (i : Fin L.dim) : Bool :=
  decide ((B).key i = k.1 ∧ basisPattern (Q).accepted i = k.2)

private def recordProjector (k : (B).PublicKey) : Operator L.dim :=
  selectionProjector (fun i => ((Q).layout false).flag P n false i && keyMatch L k i)

private theorem project_density (k : (B).PublicKey) :
    recordProjector L k * (Q).density * (recordProjector L k)ᴴ = (B).publicDensity k := by
  rw [recordProjector, ← selection_eq_conjugation]
  ext i j : 1
  change selection (fun i => ((Q).layout false).flag P n false i && keyMatch L k i) (Q).density i j =
    selection (keyMatch L k) (selection (((Q).layout false).flag P n false) (Q).density) i j
  cases h₁ : ((Q).layout false).flag P n false i <;> cases h₂ : ((Q).layout false).flag P n false j <;>
    cases h₃ : keyMatch L k i <;> cases h₄ : keyMatch L k j <;> simp [selection,h₁,h₂,h₃,h₄]

private def extractBasis (e : Fin M) (k : Fin (L.publicRecords e).size) :
    Matrix (Fin L.dim) (Fin (prog[e,k]).dim) ℂ := ProverResponseLaw.insert (L.extract e key[k])

private def extractBlock (e : Fin M) (k : Fin (L.publicRecords e).size) (ρ : Operator L.dim) :
    Operator (prog[e,k]).dim := ρ.submatrix (L.extract e key[k]) (L.extract e key[k])

private theorem extract_density (e : Fin M) (k : Fin (L.publicRecords e).size) (ρ : Operator L.dim) :
    (extractBasis L e k)ᴴ * ρ * extractBasis L e k = extractBlock L e k ρ := by
  let f : Fin (prog[e,k]).dim ↪ Fin L.dim := L.extract e key[k]
  have entry (i : Fin (prog[e,k]).dim) (x : Fin L.dim) : ((extractBasis L e k)ᴴ * ρ) i x = ρ (f i) x := by
    simp [extractBasis, ProverResponseLaw.insert, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, ite_mul, f]
  ext i j : 1
  rw [Matrix.mul_apply]
  change (∑ a, ((extractBasis L e k)ᴴ * ρ) i a * (if a = f j then 1 else 0)) = ρ (f i) (f j)
  simp only [entry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem weighted_state (e : Fin M) (k : Fin (L.publicRecords e).size) :
    (L.publicWeight e k) • (test[e,k]).state =
      (1/2 : ℝ) • ((prog[e,k]).preparation * extractBlock L e k ((B).publicDensity key[k]) * (prog[e,k]).preparationᴴ) := by
  let ρ := (B).publicDensity key[k]
  let w := ρ.trace.re
  let A := (prog[e,k]).preparation
  let σ := extractBlock L e k ρ
  change w • ((1/2 : ℝ) • (A * ((↑w⁻¹ : ℂ) • σ) * Aᴴ)) = (1/2 : ℝ) • (A * σ * Aᴴ)
  have commute : w • (((w⁻¹ : ℝ) : ℂ) • (A * σ * Aᴴ)) = A * σ * Aᴴ := by
    by_cases hz : w = 0
    · have pos : ρ.PosSemidef := selection_pos _ (Q).accepted.statePos
      have zero : ρ.trace = 0 := Complex.ext hz (Complex.nonneg_iff.mp pos.trace_nonneg).2.symm
      have rzero := pos.trace_eq_zero_iff.mp zero
      simp [σ,extractBlock,rzero]
    · change ((w : ℂ) • (((w⁻¹ : ℝ) : ℂ) • (A * σ * Aᴴ))) = _
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hz, Complex.ofReal_one, one_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, commute]

/-- Measure the public key and pattern, extract the submitted registers,
and apply the normalized controlled opening gate. -/
def recordedKraus (e : Fin M) (k : Fin (L.publicRecords e).size) : Matrix (Fin (test[e,k]).dim) (Fin L.dim) ℂ :=
  Real.sqrt (1/2) • ((prog[e,k]).preparation * (extractBasis L e k)ᴴ * recordProjector L key[k])

theorem recorded_state (e : Fin M) (k : Fin (L.publicRecords e).size) :
    recordedKraus L e k * (Q).density * (recordedKraus L e k)ᴴ = (L.publicWeight e k) • (test[e,k]).state := by
  have half : Real.sqrt (1/2) * Real.sqrt (1/2) = (1/2 : ℝ) := by rw [← pow_two,Real.sq_sqrt (by norm_num)]
  rw [weighted_state,recordedKraus,scaled_conjugation,half]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  calc
    _ = (prog[e,k]).preparation * ((extractBasis L e k)ᴴ *
        (recordProjector L key[k] * (Q).density * (recordProjector L key[k])ᴴ) * extractBasis L e k) *
        (prog[e,k]).preparationᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [project_density, extract_density]

private theorem control_gram (G₀ : ControlProgram P n) :
    G₀.preparationᴴ * G₀.preparation = (1 : Operator G₀.dim) + 1 := by
  let A := OwfCommit.RecordedConflict.ControlProgram.coord G₀
  ext i j : 1
  rw [Matrix.mul_apply, ← A.symm.sum_comp, Fintype.sum_sum_type]
  simp only [ControlProgram.preparation, Matrix.of_apply, Matrix.conjTranspose_apply,
    A, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  change (((1 : Operator G₀.dim)ᴴ * (1 : Operator G₀.dim)) i j + (G₀.U.valᴴ * G₀.U.val) i j) = _
  have gram : G₀.U.valᴴ * G₀.U.val = 1 := Unitary.coe_star_mul_self G₀.U
  rw [Matrix.conjTranspose_one, Matrix.one_mul, gram, Matrix.add_apply]

private theorem extract_iso (e : Fin M) (k : Fin (L.publicRecords e).size) :
    (extractBasis L e k)ᴴ * extractBasis L e k = 1 := by
  rw [← Matrix.mul_one (extractBasis L e k)ᴴ, extract_density]
  ext i j : 1
  simp [extractBlock, Matrix.one_apply, (L.extract e key[k]).injective.eq_iff]

private theorem recorded_subprojector (e : Fin M) (k : Fin (L.publicRecords e).size) :
    (recordProjector L key[k] - (recordedKraus L e k)ᴴ * recordedKraus L e k).PosSemidef := by
  let C := (prog[e,k]).preparation
  let J := extractBasis L e k
  let S := recordProjector L key[k]
  let D₀ := Real.sqrt (1/2) • C
  have iso : D₀ᴴ * D₀ = 1 := by
    have half : Real.sqrt (1/2) * Real.sqrt (1/2) = (1/2 : ℝ) := by rw [← pow_two, Real.sq_sqrt (by norm_num)]
    dsimp only [D₀]
    rw [scaled_gram, half]
    change (1/2 : ℝ) • ((prog[e,k]).preparationᴴ * (prog[e,k]).preparation) = 1
    rw [control_gram, smul_add, ← add_smul]
    norm_num
  have Jiso : Jᴴ * J = 1 := extract_iso L e k
  have same : Sᴴ = S := projector_selfAdjoint _
  have square : S * S = S := projector_square _
  let W := (1 : Operator L.dim) - J * Jᴴ
  have Wstar : Wᴴ = W := by simp [W, Matrix.conjTranspose_mul]
  have Wid : W * W = W := by
    change W * (1-J*Jᴴ) = W
    have zero : W * J = 0 := by
      change (1-J*Jᴴ) * J = 0
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Jiso, Matrix.mul_one, sub_self]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc W, zero, Matrix.zero_mul, sub_zero]
  have Wpos : W.PosSemidef := by
    have gram : Wᴴ * W = W := by rw [Wstar, Wid]
    exact gram ▸ Matrix.posSemidef_conjTranspose_mul_self W
  have factor : recordedKraus L e k = D₀ * Jᴴ * S := by
    unfold recordedKraus D₀ C J S
    simp only [Matrix.smul_mul]
  rw [factor, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have target : S - Sᴴ * (J * D₀ᴴ) * (D₀ * Jᴴ * S) = Sᴴ * W * S := by
    calc
      _ = S - Sᴴ * J * (D₀ᴴ * D₀) * Jᴴ * S := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [iso, Matrix.mul_one]
        dsimp only [W]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, same, square, Matrix.mul_assoc]
  rw [target]
  exact Wpos.conjTranspose_mul_mul_same S

private theorem recorded_projectors (e : Fin M) :
    (∑ k : Fin (L.publicRecords e).size, recordProjector L key[k]) =
      selectionProjector (((Q).layout false).flag P n false) := by
  change (∑ k : Fin (Fintype.card (B).PublicKey), recordProjector L key[k]) = _
  rw [(B).publicIndex.sum_comp (recordProjector L)]
  ext i j : 1
  rw [Matrix.sum_apply]
  by_cases equal : i = j
  · subst j
    let actual : (B).PublicKey := ((B).key i,basisPattern (Q).accepted i)
    rw [Finset.sum_eq_single_of_mem actual (Finset.mem_univ _)]
    · simp [recordProjector,selectionProjector,keyMatch,actual]
    · intro a _ other
      have hn : ¬ ((B).key i = a.1 ∧ basisPattern (Q).accepted i = a.2) := fun pair =>
        other (Prod.ext pair.1.symm pair.2.symm)
      simp [recordProjector,selectionProjector,keyMatch,hn]
  · simp [recordProjector,selectionProjector,Matrix.diagonal_apply_ne _ equal]

private theorem recorded_residual (e : Fin M) :
    (1 - ∑ k, (recordedKraus L e k)ᴴ * recordedKraus L e k).PosSemidef := by
  have hs : (∑ k : Fin (L.publicRecords e).size,
      (recordProjector L key[k] - (recordedKraus L e k)ᴴ * recordedKraus L e k)).PosSemidef :=
    Matrix.posSemidef_sum _ (fun k _ => recorded_subprojector L e k)
  rw [Finset.sum_sub_distrib, recorded_projectors L e] at hs
  have support := projector_le_one (((Q).layout false).flag P n false)
  convert support.add hs using 1
  abel

end Recorded

section Mixing

open private OwfCommit.OpeningMixture.coords OwfCommit.OpeningMixture.branch
  OwfCommit.OpeningMixture.prob OwfCommit.OpeningMixture.prob_nonneg
  OwfCommit.OpeningMixture.prob_mass from OwfCommit.Opening.OpeningMixture
open private OwfCommit.HeavyOpeningMap.inject OwfCommit.HeavyOpeningMap.embed
  OwfCommit.HeavyOpeningMap.sum_embed OwfCommit.HeavyOpeningMap.inject_iso
  OwfCommit.HeavyOpeningMap.submatrix_sum from OwfCommit.Recording.HeavySources.OpeningMap

set_option quotPrecheck false
set_option maxHeartbeats 1500000

private def place {I : Type} [Fintype I] (T : I → OpeningTest) (i : I) :
    Matrix (Fin (Fintype.card (Σ i, Fin (T i).dim))) (Fin (T i).dim) ℂ :=
  (OwfCommit.HeavyOpeningMap.inject (d := fun i => (T i).dim) i).submatrix
    (OwfCommit.OpeningMixture.coords T) (Equiv.refl _)

private theorem place_iso {I : Type} [Fintype I] (T : I → OpeningTest) (i : I) :
    (place T i)ᴴ * place T i = 1 := by
  rw [place, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    OwfCommit.HeavyOpeningMap.inject_iso, Matrix.submatrix_one_equiv]

private theorem place_sum {I : Type} [Fintype I] [DecidableEq I] (T : I → OpeningTest) (A : ∀ i, Operator (T i).dim) :
    (∑ i, place T i * A i * (place T i)ᴴ) =
      (blockDiagonal' A).submatrix (OwfCommit.OpeningMixture.coords T) (OwfCommit.OpeningMixture.coords T) := by
  let layout := OwfCommit.OpeningMixture.coords T
  have each (i : I) : place T i * A i * (place T i)ᴴ =
      (OwfCommit.HeavyOpeningMap.embed i (A i)).submatrix layout layout := by
    unfold place OwfCommit.HeavyOpeningMap.embed
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul_equiv _ _ layout (Equiv.refl _) layout,
      ← Matrix.submatrix_mul_equiv _ _ layout (Equiv.refl _) (Equiv.refl _)]
    rfl
  simp_rw [each]
  rw [← OwfCommit.HeavyOpeningMap.submatrix_sum, OwfCommit.HeavyOpeningMap.sum_embed]

private theorem castWeight {d : ℕ} (a : ℝ) (ρ : Operator d) : (a : ℂ) • ρ = a • ρ := by
  ext i j : 1
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

open private OwfCommit.CircuitSoundness.Length.controlledTest from OwfCommit.Arguments.Soundness.CircuitSoundness

variable {P : BitProtocol} {n M : ℕ} (L : Length P n M)

local notation "Q" => L.round
local notation "leaf[" e "]" => OwfCommit.CircuitSoundness.Length.controlledTest L e
local notation "branches" => OwfCommit.OpeningMixture.branch (Q).accepted.coherent L.recordedTest

private def branchRank : Bool × Fin M → ℕ
  | (false,e) => Fintype.card (Fin e.val → Bool)
  | (true,e) => (L.publicRecords e).size

private def branchKraus : (i : Bool × Fin M) → Fin (branchRank L i) →
    Matrix (Fin (branches i).dim) (Fin L.dim) ℂ
  | (false,e), a => coherentKraus (Q) e ((Fintype.equivFin _).symm a)
  | (true,e), k => place (leaf[e]) k * recordedKraus L e k

private theorem branch_state (i : Bool × Fin M) :
    (∑ a, branchKraus L i a * (Q).density * (branchKraus L i a)ᴴ) = (branches i).state := by
  rcases i with ⟨_ | _,e⟩
  · change (∑ a : Fin (Fintype.card (Fin e.val → Bool)), coherentKraus (Q) e ((Fintype.equivFin _).symm a) *
      (Q).density * (coherentKraus (Q) e ((Fintype.equivFin _).symm a))ᴴ) = ((Q).accepted.coherent e).state
    rw [(Fintype.equivFin (Fin e.val → Bool)).symm.sum_comp (fun a => coherentKraus (Q) e a * (Q).density *
      (coherentKraus (Q) e a)ᴴ)]
    exact coherent_state (Q) e
  · have each (k : Fin (L.publicRecords e).size) : branchKraus L (true,e) k * (Q).density *
        (branchKraus L (true,e) k)ᴴ = place (leaf[e]) k * ((L.publicWeight e k) • (leaf[e] k).state) * (place (leaf[e]) k)ᴴ := by
      rw [← recorded_state]
      simp only [branchKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [each]
    change _ = (blockDiagonal' (fun k => (↑(L.publicWeight e k) : ℂ) • (leaf[e] k).state)).submatrix
      (OwfCommit.OpeningMixture.coords (leaf[e])) (OwfCommit.OpeningMixture.coords (leaf[e]))
    simp only [castWeight]
    exact place_sum (leaf[e]) (fun k => (L.publicWeight e k) • (leaf[e] k).state)

private abbrev Choice := Σ i : Bool × Fin M, Fin (branchRank L i)

/-- Choose a uniform edge slot and the coherent or recorded arm with
respective weights one quarter and three quarters. -/
def kraus (c : Choice L) : Matrix (Fin L.test.dim) (Fin L.dim) ℂ :=
  Real.sqrt (OwfCommit.OpeningMixture.prob c.1) • (place branches c.1 * branchKraus L c.1 c.2)

/-- The canonical test state is the Kraus image of the common response
density before any opening verification or challenge. -/
theorem state_eq : (∑ c : Choice L, kraus L c * (Q).density * (kraus L c)ᴴ) = L.test.state := by
  rw [Fintype.sum_sigma]
  have each (i : Bool × Fin M) (a : Fin (branchRank L i)) :
      kraus L ⟨i,a⟩ * (Q).density * (kraus L ⟨i,a⟩)ᴴ =
        place branches i * (OwfCommit.OpeningMixture.prob i •
          (branchKraus L i a * (Q).density * (branchKraus L i a)ᴴ)) * (place branches i)ᴴ := by
    unfold kraus
    rw [scaled_conjugation, ← pow_two, Real.sq_sqrt (OwfCommit.OpeningMixture.prob_nonneg i)]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [each, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.smul_sum, branch_state]
  change _ = (blockDiagonal' (fun i => (↑(OwfCommit.OpeningMixture.prob i) : ℂ) • (branches i).state)).submatrix
    (OwfCommit.OpeningMixture.coords branches) (OwfCommit.OpeningMixture.coords branches)
  simp only [castWeight]
  exact place_sum branches (fun i => OwfCommit.OpeningMixture.prob i • (branches i).state)

private theorem branch_residual (i : Bool × Fin M) :
    (1 - ∑ a, (branchKraus L i a)ᴴ * branchKraus L i a).PosSemidef := by
  rcases i with ⟨_ | _,e⟩
  · change (1 - ∑ a : Fin (Fintype.card (Fin e.val → Bool)), (coherentKraus (Q) e ((Fintype.equivFin _).symm a))ᴴ *
      coherentKraus (Q) e ((Fintype.equivFin _).symm a)).PosSemidef
    rw [(Fintype.equivFin (Fin e.val → Bool)).symm.sum_comp (fun a => (coherentKraus (Q) e a)ᴴ * coherentKraus (Q) e a),
      coherent_gram]
    exact projector_le_one _
  · have each (k : Fin (L.publicRecords e).size) : (branchKraus L (true,e) k)ᴴ * branchKraus L (true,e) k =
        (recordedKraus L e k)ᴴ * recordedKraus L e k := by
      change (place (leaf[e]) k * recordedKraus L e k)ᴴ * (place (leaf[e]) k * recordedKraus L e k) = _
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (recordedKraus L e k)ᴴ, place_iso, Matrix.mul_one]
    simp_rw [each]
    exact recorded_residual L e

private theorem residual : (1 - ∑ c : Choice L, (kraus L c)ᴴ * kraus L c).PosSemidef := by
  rw [Fintype.sum_sigma]
  have each (i : Bool × Fin M) (a : Fin (branchRank L i)) :
      (kraus L ⟨i,a⟩)ᴴ * kraus L ⟨i,a⟩ =
        OwfCommit.OpeningMixture.prob i • ((branchKraus L i a)ᴴ * branchKraus L i a) := by
    unfold kraus
    rw [scaled_gram, ← pow_two, Real.sq_sqrt (OwfCommit.OpeningMixture.prob_nonneg i), Matrix.conjTranspose_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (branchKraus L i a)ᴴ, place_iso, Matrix.mul_one]
  simp_rw [each, ← Finset.smul_sum]
  have first : ((1 - ∑ i : Bool × Fin M, OwfCommit.OpeningMixture.prob i) • (1 : Operator L.dim)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr (OwfCommit.OpeningMixture.prob_mass L.positive))
  have sectors := Matrix.posSemidef_sum (Finset.univ : Finset (Bool × Fin M)) (fun i _ =>
    (branch_residual L i).smul (OwfCommit.OpeningMixture.prob_nonneg i))
  convert first.add sectors using 1
  simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  abel

/-- The entire selected graph opening is an explicitly trace-decreasing
preparation, before the native attack installs the residual abort. -/
def preparation : NPOpeningAttack.Preparation L.dim L.test.dim where
  rank := Fintype.card (Choice L)
  kraus i := kraus L ((Fintype.equivFin _).symm i)
  residual := by
    rw [(Fintype.equivFin (Choice L)).symm.sum_comp (fun c => (kraus L c)ᴴ * kraus L c)]
    exact residual L

theorem preparation_state : (preparation L).apply (Q).density = L.test.state := by
  unfold NPOpeningAttack.Preparation.apply
  change (∑ i : Fin (Fintype.card (Choice L)), kraus L ((Fintype.equivFin _).symm i) * (Q).density *
    (kraus L ((Fintype.equivFin _).symm i))ᴴ) = _
  rw [(Fintype.equivFin (Choice L)).symm.sum_comp (fun c => kraus L c * (Q).density * (kraus L c)ᴴ)]
  exact state_eq L

private def armWeight (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

private theorem arm_nonneg (b : Bool) : 0 ≤ armWeight b := by cases b <;> norm_num [armWeight]

private abbrev EdgeChoice (e : Fin M) := Σ b : Bool, Fin (branchRank L (b,e))

private def edgeKraus (e : Fin M) (c : EdgeChoice L e) : Matrix (Fin L.test.dim) (Fin L.dim) ℂ :=
  Real.sqrt (armWeight c.1) • (place branches (c.1,e) * branchKraus L (c.1,e) c.2)

private theorem edge_gram (e : Fin M) (b : Bool) (a : Fin (branchRank L (b,e))) :
    (edgeKraus L e ⟨b,a⟩)ᴴ * edgeKraus L e ⟨b,a⟩ =
      armWeight b • ((branchKraus L (b,e) a)ᴴ * branchKraus L (b,e) a) := by
  unfold edgeKraus
  rw [scaled_gram, ← pow_two, Real.sq_sqrt (arm_nonneg b), Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (branchKraus L (b,e) a)ᴴ, place_iso, Matrix.mul_one]

private theorem edge_residual (e : Fin M) :
    (1 - ∑ c : EdgeChoice L e, (edgeKraus L e c)ᴴ * edgeKraus L e c).PosSemidef := by
  rw [Fintype.sum_sigma]
  simp_rw [edge_gram, ← Finset.smul_sum]
  have sectors := Matrix.posSemidef_sum (Finset.univ : Finset Bool) (fun b _ =>
    (branch_residual L (b,e)).smul (arm_nonneg b))
  have mass : (∑ b, armWeight b) = 1 := by rw [Fintype.sum_bool]; norm_num [armWeight]
  simpa only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mass, one_smul] using sectors

/-- Run the two opening arms on a slot chosen before the graph
interaction. The slot probability is accounted for by the outer sampler. -/
def atEdge (e : Fin M) : NPOpeningAttack.Preparation L.dim L.test.dim where
  rank := Fintype.card (EdgeChoice L e)
  kraus i := edgeKraus L e ((Fintype.equivFin _).symm i)
  residual := by
    rw [(Fintype.equivFin (EdgeChoice L e)).symm.sum_comp (fun c => (edgeKraus L e c)ᴴ * edgeKraus L e c)]
    exact edge_residual L e

private theorem atEdge_apply (e : Fin M) (ρ : Operator L.dim) :
    (atEdge L e).apply ρ = ∑ c : EdgeChoice L e, edgeKraus L e c * ρ * (edgeKraus L e c)ᴴ := by
  unfold NPOpeningAttack.Preparation.apply
  exact (Fintype.equivFin (EdgeChoice L e)).symm.sum_comp (fun c => edgeKraus L e c * ρ * (edgeKraus L e c)ᴴ)

private theorem edge_weight (e : Fin M) (b : Bool) (a : Fin (branchRank L (b,e))) (ρ : Operator L.dim) :
    ((M : ℝ)⁻¹) • (edgeKraus L e ⟨b,a⟩ * ρ * (edgeKraus L e ⟨b,a⟩)ᴴ) =
      kraus L ⟨(b,e),a⟩ * ρ * (kraus L ⟨(b,e),a⟩)ᴴ := by
  unfold edgeKraus kraus
  rw [scaled_conjugation, scaled_conjugation, ← pow_two, Real.sq_sqrt (arm_nonneg b),
    ← pow_two, Real.sq_sqrt (OwfCommit.OpeningMixture.prob_nonneg (b,e)), smul_smul]
  rw [mul_comm ((M : ℝ)⁻¹), ← div_eq_mul_inv]
  rfl

/-- Choosing the slot before the response and applying the corresponding
opening preparation has the same state as the canonical weighted test. -/
theorem atEdge_average : (∑ e : Fin M, ((M : ℝ)⁻¹) • (atEdge L e).apply (Q).density) = L.test.state := by
  rw [← state_eq, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp_rw [atEdge_apply, Fintype.sum_sigma, Finset.smul_sum, edge_weight]
  exact Finset.sum_comm

end Mixing

end
end OwfCommit.NPGraphPreparation
