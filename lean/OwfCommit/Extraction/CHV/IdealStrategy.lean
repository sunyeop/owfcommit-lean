import OwfCommit.Extraction.CHV.QueryStrategy
import OwfCommit.Recording.Estimates.TrialDilation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

/-! Ideal CHV node operations on the native sender's instruments. Each
row uses its actual fine Kraus paths. A binary phase test totalizes the
reply bit and a separate native report propagates malformed outcomes. -/
namespace OwfCommit.CHVIdealStrategy

open ClassicalInteraction InteractiveHashing Matrix ProverInstruments RewindCircuit
open HeavyParentInstrument
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput

section Node

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

private abbrev RowPath (h : Bits w) := (P h).Path

/-- Only the tested bit is totalized. `P.report` continues to distinguish
native invalid paths from actual false answers. -/
def bit (h : Bits w) (p : RowPath P h) : Bool := (((P h).report p).map Prod.fst).getD false

private def fineEffect (h : Bits w) (p : RowPath P h) : Operator d :=
  ∑ i, ((P h).instrument.kraus p i)ᴴ * (P h).instrument.kraus p i

def effect (h : Bits w) (c : Bool) : Operator d :=
  ∑ p : RowPath P h, if bit P h p = c then fineEffect P h p else 0

theorem effect_positive (h : Bits w) (c : Bool) : (effect P h c).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro p _
  split
  · apply Matrix.posSemidef_sum
    intro i _
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · exact Matrix.PosSemidef.zero

theorem effect_add (h : Bits w) (c : Bool) : effect P h c + effect P h (!c) = 1 := by
  rw [effect,effect,← Finset.sum_add_distrib,← (P h).instrument.complete]
  apply Finset.sum_congr rfl
  intro p _
  cases c <;> cases bit P h p <;> simp [fineEffect]

theorem effect_dilation (h : Bits w) (c : Bool) :
    let I := (P h).instrument
    (InstrumentDilation.embed I)ᴴ * (TrialDilation.projector I (fun p => bit P h p == c) *
      InstrumentDilation.embed I) = effect P h c := by
  dsimp only
  rw [TrialDilation.compress_projector]
  simp only [effect,fineEffect,TrialDilation.effect,beq_iff_eq]

private abbrev count (w : ℕ) : ℝ := Fintype.card (Bits w)

private theorem count_pos (w : ℕ) : 0 < count w := by
  have h : 0 < Fintype.card (Bits w) := Fintype.card_pos
  exact_mod_cast h

def want (y : Bits (w+1)) (h : Bits w) : Bool := innerProduct (cons true h) y

def meanEffect (y : Bits (w+1)) : Operator d :=
  (count w)⁻¹ • ∑ h : Bits w, effect P h (want y h)

theorem meanEffect_positive (y : Bits (w+1)) : (meanEffect P y).PosSemidef :=
  (Matrix.posSemidef_sum _ (fun h _ => effect_positive P h (want y h))).smul
    (inv_nonneg.mpr (count_pos w).le)

/-- The Gram from CHV Equation (12), on the input to the fresh row
instrument. The mixture coin gives an explicit positive lower bound. -/
def coinGram (η : ℝ) (y : Bits (w+1)) : Operator d :=
  η • (1 : Operator d) + (1-2*η) • meanEffect P y

theorem coinGram_posDef (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1)) :
    (coinGram P η y).PosDef := by
  have base : (η • (1 : Operator d)).PosDef := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.posDef_diagonal_iff]
    intro i
    change (0 : ℂ) < η • (1 : ℂ)
    rw [Complex.real_smul, mul_one]
    exact_mod_cast ηpos
  exact base.add_posSemidef ((meanEffect_positive P y).smul (by linarith))

private abbrev StepPath := Σ h : Bits w, Bool × RowPath P h

private def weight (η : ℝ) (r : Bool) : ℝ := if r then η else 1-η

private def stepKraus (η : ℝ) (y : Bits (w+1)) (a : StepPath P)
    (i : Fin ((P a.1).instrument.rank a.2.2)) : Operator d :=
  if bit P a.1 a.2.2 = xor (want y a.1) a.2.1 then
    Real.sqrt (weight η a.2.1 / count w) • (P a.1).instrument.kraus a.2.2 i
  else 0

private theorem scaledGram (r : ℝ) (hr : 0 ≤ r) (K : Operator d) :
    (Real.sqrt r • K)ᴴ * (Real.sqrt r • K) = r • (Kᴴ * K) := by
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [← pow_two,Real.sq_sqrt hr]

private theorem stepKraus_row (η : ℝ) (ηpos : 0 ≤ η) (ηupper : η ≤ 1/2)
    (y : Bits (w+1)) (h : Bits w) (r : Bool) :
    (∑ p : RowPath P h, ∑ i, (stepKraus P η y ⟨h,r,p⟩ i)ᴴ * stepKraus P η y ⟨h,r,p⟩ i) =
      (weight η r / count w) • effect P h (xor (want y h) r) := by
  have hweight : 0 ≤ weight η r / count w := by
    apply div_nonneg _ (count_pos w).le
    cases r
    · simp [weight]; linarith
    · simpa [weight] using ηpos
  rw [effect,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hbit : bit P h p = xor (want y h) r
  · simp only [hbit,stepKraus,ite_true,scaledGram _ hweight,fineEffect,Finset.smul_sum]
  · simp [stepKraus,hbit]

theorem stepKraus_gram (η : ℝ) (ηpos : 0 ≤ η) (ηupper : η ≤ 1/2) (y : Bits (w+1)) :
    (∑ a : StepPath P, ∑ i, (stepKraus P η y a i)ᴴ * stepKraus P η y a i) = coinGram P η y := by
  have allRows (h : Bits w) :
      ((1-η) / count w) • effect P h (want y h) + (η / count w) • effect P h (!(want y h)) =
        (count w)⁻¹ • (η • (1 : Operator d) + (1-2*η) • effect P h (want y h)) := by
    rw [← effect_add P h (want y h)]
    simp only [smul_add,smul_smul,div_eq_mul_inv]
    module
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type,stepKraus_row P η ηpos ηupper y]
  change (∑ h : Bits w, ∑ r : Bool, (weight η r / count w) • effect P h (xor (want y h) r)) = _
  simp_rw [Fintype.sum_bool]
  simp only [weight,Bool.false_eq_true,ite_false,ite_true,Bool.xor_false,Bool.xor_true]
  rw [show (∑ h : Bits w, ((η/count w) • effect P h (!(want y h)) +
      ((1-η)/count w) • effect P h (want y h))) = (∑ h : Bits w,
        (count w)⁻¹ • (η • (1 : Operator d) + (1-2*η) • effect P h (want y h))) from
    Finset.sum_congr rfl (fun h _ => (add_comm _ _).trans (allRows h))]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_const,
    ← Finset.smul_sum,coinGram,meanEffect,smul_add]
  congr 1
  · rw [Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul]
    congr 1
    rw [inv_mul_cancel₀ (count_pos w).ne',one_mul]
  · rw [smul_smul,smul_smul,mul_comm]

private theorem normalizer_gram (G : Operator d) (positive : G.PosDef) :
    ((CFC.sqrt G)⁻¹)ᴴ * G * (CFC.sqrt G)⁻¹ = 1 := by
  let B := CFC.sqrt G
  have hermitian : Bᴴ = B := (CFC.sqrt_nonneg G).posSemidef.1
  have square : B * B = G := CFC.sqrt_mul_sqrt_self _ positive.posSemidef.nonneg
  have unit : IsUnit B := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (by
    rw [pow_two,square]
    exact positive.isUnit)
  have det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp unit
  change (B⁻¹)ᴴ * G * B⁻¹ = 1
  rw [Matrix.conjTranspose_nonsing_inv,hermitian,← square,← Matrix.mul_assoc B⁻¹ B B,
    Matrix.nonsing_inv_mul B det,Matrix.one_mul,Matrix.mul_nonsing_inv B det]

private theorem sqrt_real_smul (G : Operator d) (hG : G.PosSemidef) (s : ℝ) (hs : 0 ≤ s) :
    CFC.sqrt (s • G) = Real.sqrt s • CFC.sqrt G := by
  have ha := (hG.smul hs).nonneg
  have hb := ((CFC.sqrt_nonneg G).posSemidef.smul (Real.sqrt_nonneg s)).nonneg
  refine (CFC.sqrt_eq_iff _ _ ha hb).mpr ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two (Real.sqrt s),Real.sq_sqrt hs,
    CFC.sqrt_mul_sqrt_self G hG.nonneg]

private theorem factor_branch (G K : Operator d) (hG : G.PosDef) (p : ℝ) :
    Real.sqrt (2*p) • K =
      ((Real.sqrt p • K) * (CFC.sqrt G)⁻¹) * CFC.sqrt ((2:ℝ) • G) := by
  let B := CFC.sqrt G
  have hBB : B * B = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hUnit : IsUnit B := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (by
    rw [pow_two,hBB]
    exact hG.isUnit)
  have hDet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hUnit
  rw [sqrt_real_smul G hG.posSemidef 2 (by norm_num),Matrix.mul_smul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hDet,Matrix.mul_one,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),smul_smul]

/-- CHV Eq. (13) before reading the coin. In particular the rejected
coin branches participate in completeness. -/
def rewindInstrument (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
    (y : Bits (w+1)) : Instrument (StepPath P) d where
  rank a := (P a.1).instrument.rank a.2.2
  kraus a i := stepKraus P η y a i * (CFC.sqrt (coinGram P η y))⁻¹
  complete := by
    let L := (CFC.sqrt (coinGram P η y))⁻¹
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    calc
      _ = Lᴴ * (∑ a : StepPath P, ∑ i, (stepKraus P η y a i)ᴴ * stepKraus P η y a i) * L := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
        rfl
      _ = 1 := by
        rw [stepKraus_gram P η ηpos.le ηupper]
        exact normalizer_gram _ (coinGram_posDef P η ηpos ηupper y)

private def rewindReport (a : StepPath P) : Option (Bits w × Bool × Q) :=
  if a.2.1 then none else ((P a.1).report a.2.2).map fun (b,q) => (a.1,b,q)

/-- Run the ideal normalization and native row. A rejected coin or an
invalid native report is an actual abort. -/
def rewind (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1)) :
    Program (Option (Bits w × Bool × Q)) d :=
  OwfCommit.CHVSourceInput.reportMap (Program.ofInstrument (rewindInstrument P η ηpos ηupper y))
    (rewindReport P)

theorem rewind_abort (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1))
    (a : StepPath P) (bad : a.2.1 = true ∨ (P a.1).report a.2.2 = none) :
    (rewind P η ηpos ηupper y).report a = none := by
  change rewindReport P a = none
  rcases bad with coin | invalid
  · simp [rewindReport,coin]
  · simp [rewindReport,invalid]

theorem rewind_incompatible_zero (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1))
    (h : Bits w) (a : RowPath P h) (i : Fin ((P h).instrument.rank a))
    (incompatible : bit P h a ≠ want y h) :
    (rewindInstrument P η ηpos ηupper y).kraus ⟨h,false,a⟩ i = 0 := by
  simp [rewindInstrument,stepKraus,incompatible]

/-- Equation (20) holds on every compatible native fine path. The
operator on its right is the same normalization used by Record. -/
theorem rewind_factor (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Bits (w+1))
    (h : Bits w) (a : RowPath P h) (i : Fin ((P h).instrument.rank a))
    (compatible : bit P h a = want y h) :
    Real.sqrt (2*((1-η)/count w)) • (P h).instrument.kraus a i =
      (rewindInstrument P η ηpos ηupper y).kraus ⟨h,false,a⟩ i *
        CFC.sqrt ((2:ℝ) • coinGram P η y) := by
  simpa only [rewindInstrument,stepKraus,Bool.xor_false,compatible,ite_true,weight,Bool.false_eq_true,ite_false] using
    factor_branch (coinGram P η y) ((P h).instrument.kraus a i)
      (coinGram_posDef P η ηpos ηupper y) ((1-η)/count w)

def bias (y : Bits (w+1)) : Operator d := meanEffect P y - (1/2 : ℝ) • (1 : Operator d)

theorem coinGram_bias (η : ℝ) (y : Bits (w+1)) :
    coinGram P η y = (1/2 : ℝ) • 1 + (1-2*η) • bias P y := by
  unfold coinGram bias
  module

theorem doubledGram (η : ℝ) (y : Bits (w+1)) :
    (2 : ℝ) • coinGram P η y = 1 + (2*(1-2*η)) • bias P y := by
  rw [coinGram_bias]
  module

end Node

section Recording

private theorem sqrt_error_sq_le {d : ℕ} {G : Operator d} (hG : G.PosSemidef) :
    (1-CFC.sqrt G)ᴴ * (1-CFC.sqrt G) ≤ (1-G) * (1-G) := by
  let S := CFC.sqrt G
  have hS : S.PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hGS : S * S = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hE : (1-S)ᴴ = 1-S := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hS.1]
  change (1-S)ᴴ * (1-S) ≤ (1-G) * (1-G)
  apply Matrix.le_iff.mpr
  have ident : (1-G) * (1-G) - (1-S)ᴴ * (1-S) = (1-S)ᴴ * (G + S + S) * (1-S) := by
    rw [hE,← hGS]
    noncomm_ring
  rw [ident]
  exact ((hG.add hS).add hS).conjTranspose_mul_mul_same (1-S)

def recordSuccess {d : ℕ} (D : Operator d) (a : ℝ) : Operator d :=
  (Real.sqrt 2)⁻¹ • (1-CFC.sqrt (1+(2*a) • D))

/-- The Fourier read followed by the CHV correction equals its ideal
successful Record Kraus matrix, including its normalization. -/
theorem record_correction {d : ℕ} (D : Operator d) (a : ℝ)
    (hD : (1+(2*a) • D).PosSemidef) :
    ((-a) • ((1 : Operator d) + CFC.sqrt (1+(2*a) • D))⁻¹) * (Real.sqrt 2 • D) =
      recordSuccess D a := by
  let S := CFC.sqrt (1+(2*a) • D)
  have hh : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hs : S * S = 1+(2*a) • D := CFC.sqrt_mul_sqrt_self _ hD.nonneg
  have unit : IsUnit ((1 : Operator d) + S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef hh).isUnit
  have prod : (1+S)*(1-S) = (-(2*a)) • D := by
    calc
      _ = 1 - S*S := by noncomm_ring
      _ = _ := by rw [hs]; module
  have scalar : (-a) * Real.sqrt 2 = (Real.sqrt 2)⁻¹ * (-(2*a)) := by
    have root : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  change ((-a) • ((1 : Operator d) + S)⁻¹) * (Real.sqrt 2 • D) = (Real.sqrt 2)⁻¹ • (1-S)
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,scalar,← smul_smul,← Matrix.mul_smul,
    ← prod,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit,Matrix.one_mul]

private theorem gram_real_smul {d : ℕ} (Z : Operator d) (w : ℝ) :
    (w • Z)ᴴ * (w • Z) = (w*w) • (Zᴴ*Z) := by
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

/-- CHV Definition 4.5 remains a complete measurement when the Fourier
bound is an inequality, as for a compressed initialized row instrument. -/
theorem record_residual_pos {d : ℕ} {Y : Type} [Fintype Y] (D : Y → Operator d) (a : ℝ)
    (ha : 0 ≤ a) (hale : a ≤ 1) (hD : ∀ z, (1 + (2*a) • D z).PosSemidef)
    (hsum : ∑ z, D z * D z ≤ (1/2:ℝ) • (1:Operator d)) :
    (1 - ∑ z, (recordSuccess (D z) a)ᴴ * recordSuccess (D z) a).PosSemidef := by
  let w := (Real.sqrt 2)⁻¹
  let scale := (w*w)*((-(2*a))*(-(2*a)))
  have hw : w*w = 1/2 := by
    dsimp [w]
    rw [← pow_two,inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have point (z : Y) : (recordSuccess (D z) a)ᴴ * recordSuccess (D z) a ≤ scale • (D z * D z) := by
    let G : Operator d := 1+(2*a) • D z
    have hG : G.PosSemidef := hD z
    have hdiff : (1 : Operator d) - G = (-(2*a)) • D z := by
      dsimp only [G]
      rw [sub_add_eq_sub_sub,sub_self,zero_sub,neg_smul]
    have h := (Matrix.le_iff.mp (sqrt_error_sq_le hG)).smul (mul_self_nonneg w)
    rw [smul_sub,hdiff,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at h
    exact Matrix.le_iff.mpr (by simpa only [recordSuccess,gram_real_smul,G,w,scale,mul_assoc] using h)
  apply Matrix.le_iff.mp
  calc
    _ ≤ ∑ z, scale • (D z * D z) := Finset.sum_le_sum fun z _ => point z
    _ ≤ scale • ((1/2:ℝ) • (1:Operator d)) := by
      rw [← Finset.smul_sum]
      exact Matrix.le_iff.mpr (by
        rw [← smul_sub]
        exact (Matrix.le_iff.mp hsum).smul (mul_nonneg (mul_self_nonneg w) (mul_self_nonneg _)))
    _ = (a*a) • (1:Operator d) := by
      rw [smul_smul,show scale = (w*w)*((-(2*a))*(-(2*a))) from rfl,hw]
      congr 1
      ring
    _ ≤ 1 := Matrix.le_iff.mpr (by
      have hsq : 0 ≤ 1-a*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hale) ha]
      have h := (Matrix.PosSemidef.one : (1:Operator d).PosSemidef).smul hsq
      rwa [sub_smul,one_smul] at h)

def recordInstrument {d : ℕ} {Y : Type} [Fintype Y] (D : Y → Operator d) (a : ℝ)
    (ha : 0 ≤ a) (hale : a ≤ 1) (hD : ∀ z, (1 + (2*a) • D z).PosSemidef)
    (hsum : ∑ z, D z * D z ≤ (1/2:ℝ) • (1 : Operator d)) : Instrument (Option Y) d where
  rank _ := 1
  kraus z _ := z.elim (CFC.sqrt (1 - ∑ y, (recordSuccess (D y) a)ᴴ * recordSuccess (D y) a))
    (fun y => recordSuccess (D y) a)
  complete := by
    let sum := ∑ y, (recordSuccess (D y) a)ᴴ * recordSuccess (D y) a
    have hp : (1-sum).PosSemidef := record_residual_pos D a ha hale hD hsum
    have hroot : (CFC.sqrt (1-sum))ᴴ * CFC.sqrt (1-sum) = 1-sum := by
      rw [(CFC.sqrt_nonneg (1-sum)).posSemidef.1,CFC.sqrt_mul_sqrt_self _ hp.nonneg]
    simp only [Fintype.sum_option,Fintype.sum_unique,Option.elim_none,Option.elim_some]
    change (CFC.sqrt (1-sum))ᴴ * CFC.sqrt (1-sum) + sum = 1
    rw [hroot,sub_add_cancel]

end Recording

section Fourier

private def chi {n : ℕ} (t a : Bits n) : ℝ := if innerProduct t a then -1 else 1

private theorem chi_cons {n : ℕ} (i j : Bool) (t a : Bits n) :
    chi (cons i t) (cons j a) = (if i && j then -1 else (1:ℝ)) * chi t a := by
  cases i <;> cases j <;> cases h : innerProduct t a <;>
    simp [chi,innerProduct,Fin.cons_zero,Fin.tail_cons,h]

private theorem chi_orthogonal (n : ℕ) (a b : Bits n) :
    (∑ t : Bits n, chi t a * chi t b) = if a = b then (Fintype.card (Bits n) : ℝ) else 0 := by
  induction n with
  | zero =>
    have ha : a = b := Subsingleton.elim a b
    subst b
    simp [chi,innerProduct]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective b
    rw [← e.sum_comp,Fintype.sum_prod_type_right'
      (fun z t => chi (e (z,t)) (e (i,a)) * chi (e (z,t)) (e (j,b)))]
    have cardinal : Fintype.card (Bits (n+1)) = 2 * Fintype.card (Bits n) := by
      rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool]
    have block (t : Bits n) : (∑ z : Bool, chi (e (z,t)) (e (i,a)) * chi (e (z,t)) (e (j,b))) =
        if i=j then 2 * (chi t a * chi t b) else 0 := by
      change (∑ z : Bool, chi (cons z t) (cons i a) * chi (cons z t) (cons j b)) = _
      rw [Fintype.sum_bool]
      cases i <;> cases j <;> simp [chi_cons] <;> ring
    simp_rw [block]
    simp only [cardinal,e.injective.eq_iff]
    push_cast
    by_cases h : i=j
    · subst j
      simp only [ite_true,← Finset.mul_sum,ih,Prod.mk.injEq,true_and]
      split <;> simp
    · simp [h]

private theorem innerProduct_comm' {n : ℕ} (a b : Bits n) : innerProduct a b = innerProduct b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [innerProduct]
    rw [Bool.and_comm (a 0),ih]

private theorem chi_comm {n : ℕ} (a b : Bits n) : chi a b = chi b a :=
  congrArg (fun q => if q then (-1:ℝ) else 1) (innerProduct_comm' a b)

private theorem weightedParseval {A B : Type} [Fintype A] [Fintype B] {d : ℕ}
    (c : B → A → ℝ) (V : A → Operator d) (s : ℝ)
    (h : ∀ a b, (∑ y, c y a * c y b) = if a = b then s else 0) :
    (∑ y, (∑ a, c y a • V a) * (∑ a, c y a • V a)) = s • ∑ a, V a * V a := by
  simp_rw [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  calc
    _ = ∑ a, ∑ b, ∑ y, (c y a * c y b) • (V a * V b) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_smul,h]
      simp only [ite_smul,zero_smul,Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ ne
        simp [Ne.symm ne]
      · simp

private theorem binaryParseval {d : ℕ} (w : ℕ) (V : Bits w → Operator d) :
    (∑ y : Bits (w+1), (∑ a, chi (cons true a) y • V a)^2) =
      (2 * count w) • ∑ a, (V a)^2 := by
  simp only [pow_two]
  refine weightedParseval (fun y a => chi (cons true a) y) V _ ?_
  intro a b
  simp_rw [chi_comm (cons true _)]
  rw [chi_orthogonal]
  have cardinal : Fintype.card (Bits (w+1)) = 2 * Fintype.card (Bits w) := by
    rw [← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (w+1) => Bool)),Fintype.card_prod,Fintype.card_bool]
  rw [cardinal]
  push_cast
  have hinj : cons true a = cons true b ↔ a = b :=
    ⟨fun h => by simpa using congrArg Fin.tail h,fun h => by rw [h]⟩
  by_cases h : a = b <;> simp [hinj,h,count]

private theorem signed_square_le {d : ℕ} (E : Operator d) (hE : 0 ≤ E) (hE' : E ≤ 1) :
    (E + E - 1)^2 ≤ 1 := by
  let B := CFC.sqrt E
  have hB : Bᴴ = B := (CFC.sqrt_nonneg E).posSemidef.1
  have hBB : B * B = E := CFC.sqrt_mul_sqrt_self E hE
  have hCorr := (Matrix.le_iff.mp hE').conjTranspose_mul_mul_same B
  rw [hB] at hCorr
  have hFact : E-E*E = B*(1-E)*B := by rw [← hBB]; noncomm_ring
  rw [← hFact] at hCorr
  apply Matrix.le_iff.mpr
  have hr : (1 : Operator d) - (E+E-1)^2 = (E-E*E)+(E-E*E)+(E-E*E)+(E-E*E) := by noncomm_ring
  rw [hr]
  exact ((hCorr.add hCorr).add hCorr).add hCorr

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

def signedEffect (h : Bits w) : Operator d := effect P h false + effect P h false - 1

/-- The signed row in the Fourier sum is precisely the native response
phase restricted to initialized input and output workspace. -/
theorem signedEffect_dilation (h : Bits w) :
    let I := (P h).instrument
    let J := InstrumentDilation.embed I
    Jᴴ * (((2:ℝ) • TrialDilation.projector I (fun p => bit P h p == false) - 1) * J) =
      signedEffect P h := by
  have native := effect_dilation P h false
  dsimp only at native ⊢
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,native,
    InstrumentDilation.embed_isometry]
  unfold signedEffect
  module

private theorem signedEffect_square (h : Bits w) : signedEffect P h ^ 2 ≤ 1 := by
  apply signed_square_le _ (effect_positive P h false).nonneg
  apply Matrix.le_iff.mpr
  rw [← effect_add P h false,add_sub_cancel_left]
  exact effect_positive P h true

private theorem parity_effect (y : Bits (w+1)) (h : Bits w) :
    effect P h (want y h) = (1/2 : ℝ) • 1 + ((1/2 : ℝ) * chi (cons true h) y) • signedEffect P h := by
  have total : effect P h false + effect P h true = 1 := effect_add P h false
  have relation : effect P h true = 1 - effect P h false := eq_sub_of_add_eq' total
  cases parity : innerProduct (cons true h) y <;>
    simp only [want,chi,parity,Bool.false_eq_true,ite_false,ite_true,signedEffect,relation] <;> module

theorem bias_fourier (y : Bits (w+1)) :
    bias P y = (2*count w)⁻¹ • ∑ h, chi (cons true h) y • signedEffect P h := by
  rw [bias,meanEffect]
  simp_rw [parity_effect P y,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_add,smul_smul]
  have hc : (count w)⁻¹ * (count w * (1/2)) = (1/2 : ℝ) := by
    rw [← mul_assoc,inv_mul_cancel₀ (count_pos w).ne',one_mul]
  rw [hc,add_sub_cancel_left,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [smul_smul]
  congr 1
  field_simp [ne_of_gt (count_pos w)]

theorem bias_parseval_le : ∑ y, bias P y * bias P y ≤ (1/2 : ℝ) • (1 : Operator d) := by
  let s := (2*count w)⁻¹
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have square_bound : ∑ h, signedEffect P h * signedEffect P h ≤ count w • (1 : Operator d) := by
    calc
      _ ≤ ∑ _ : Bits w, (1 : Operator d) := Finset.sum_le_sum fun h _ => by
        simpa only [pow_two] using signedEffect_square P h
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  have sumScale : (s*s)*(2*count w)*count w = (1/2:ℝ) := by
    dsimp [s]
    field_simp [ne_of_gt (count_pos w)]
  simp_rw [bias_fourier P,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  change (∑ y, (s*s) • _) ≤ _
  rw [← Finset.smul_sum,← show (∑ y : Bits (w+1), (∑ h, chi (cons true h) y • signedEffect P h)^2) =
    ∑ y : Bits (w+1), (∑ h, chi (cons true h) y • signedEffect P h) *
      (∑ h, chi (cons true h) y • signedEffect P h) from by simp only [pow_two],binaryParseval]
  simp only [pow_two,smul_smul]
  have result := (Matrix.le_iff.mp square_bound).smul (mul_nonneg (mul_nonneg hs hs) (by positivity : 0 ≤ 2*count w))
  rw [smul_sub,smul_smul,sumScale] at result
  exact Matrix.le_iff.mpr result

/-- Actual normalized CHV Record on the same native memory; the residual
square root supplies its abort outcome. -/
def record (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) : Program (Option (Bits (w+1))) d :=
  Program.ofInstrument (recordInstrument (bias P) (1-2*η) (by linarith) (by linarith)
    (fun y => by rw [← doubledGram P η y]; exact (coinGram_posDef P η ηpos ηupper y).posSemidef.smul (by norm_num : (0:ℝ) ≤ 2))
    (bias_parseval_le P))

end Fourier

section Strategy

/-- A physical round at one already reached node. On a switching round,
the same register is used for both the record and the rewound reply. -/
structure Node (Q : Type) (d : ℕ) (_pos w : ℕ) (_q : Q) where
  rewind : Bits (w+1) → Program (Option (Bits w × Bool × Q)) d
  recordThenRewind : Program (Option (Bits w × Bool × Q × Bits (w+1))) d

variable {Q : Type} {d w : ℕ}

private def nextAfterRecord (P : Bits w → Program (Option (Bool × Q)) d)
    (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :
    Option (Bits (w+1)) → Program (Option (Bits w × Bool × Q × Bits (w+1))) d
  | none => Program.pure none d
  | some z => OwfCommit.CHVSourceInput.reportMap (rewind P η ηpos ηupper z)
      (Option.map fun (h,b,q) => (h,b,q,z))

def recordThenRewind (P : Bits w → Program (Option (Bool × Q)) d)
    (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :
    Program (Option (Bits w × Bool × Q × Bits (w+1))) d :=
  (record P η ηpos ηupper).continueWith (nextAfterRecord P η ηpos ηupper)

/-- The record posterior, including its entanglement with any untouched
reference, is exactly the input to the new-target rewind. -/
theorem recordThenRewind_branch (P : Bits w → Program (Option (Bool × Q)) d)
    (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (z : Bits (w+1))
    (q : (rewind P η ηpos ηupper z).Path) {ref : ℕ} (ρ : JointOperator d ref) :
    (recordThenRewind P η ηpos ηupper).instrument.branch ⟨some z,q⟩ ρ =
      (rewind P η ηpos ηupper z).instrument.branch q ((record P η ηpos ηupper).instrument.branch (some z) ρ) := by
  let N := record P η ηpos ηupper
  let J (t : N.Path) := nextAfterRecord P η ηpos ηupper t
  exact @keepDependent_branch d N.Path N.pathFintype (fun t => (J t).Path)
    (fun t => (J t).pathFintype) N.instrument (fun t => (J t).instrument) ref ρ (some z) q

variable (nodes : ∀ pos w q, Node Q d pos w q)

private def prepend {r k : ℕ} (row : Bits (k+r)) (b : Bool)
    (later : Program (Option (PublicTranscript r k × Q)) d) :
    Program (Option (PublicTranscript (r+1) k × Q)) d :=
  OwfCommit.CHVSourceInput.reportMap later (Option.map fun (τ,q) => (((row,b),τ),q))

def normal : (r k pos : ℕ) → Bits (k+r) → Q → Program (Option (PublicTranscript r k × Q)) d
  | 0, _, _, _, q => Program.pure (some ((),q)) d
  | r+1, k, pos, y, q => ((nodes pos (k+r) q).rewind y).continueWith fun
    | none => Program.pure none d
    | some (row,b,next) => prepend row b (normal r k (pos+1) (Fin.tail y) next)

def switchAt : (r k pos : ℕ) → Fin r → Bits (k+r) → Q → Program (Option (PublicTranscript r k × Q)) d
  | 0, _, _, i, _, _ => i.elim0
  | r+1, k, pos, i, y, q => Fin.cases
    ((nodes pos (k+r) q).recordThenRewind.continueWith fun
      | none => Program.pure none d
      | some (row,b,next,z) => prepend row b (normal nodes r k (pos+1) (Fin.tail z) next))
    (fun j => ((nodes pos (k+r) q).rewind y).continueWith fun
      | none => Program.pure none d
      | some (row,b,next) => prepend row b (switchAt r k (pos+1) j (Fin.tail y) next)) i

def branch (r k pos : ℕ) (s : Fin (r+1)) (y : Bits (k+r)) (q : Q) :
    Program (Option (PublicTranscript r k × Q)) d :=
  Fin.cases (normal nodes r k pos y q) (fun j => switchAt nodes r k pos j y q) s

/-- Construction 4.8 samples the strategy independently of the input.
Index zero never records; each positive index records at its predecessor. -/
def choose (r k pos : ℕ) (y : Bits (k+r)) (q : Q) : Program (Option (PublicTranscript r k × Q)) d :=
  (Program.draw (PMF.uniformOfFintype (Fin (r+1))) d).continueWith fun s => branch nodes r k pos s y q

theorem choose_law (r k pos : ℕ) (y : Bits (k+r)) (q : Q) (ρ : State d) :
    (choose nodes r k pos y q).run ρ =
      (PMF.uniformOfFintype (Fin (r+1))).bind fun s => (branch nodes r k pos s y q).run ρ := by
  rw [choose,Program.run_continueWith,Program.run_draw,PMF.bind_map]
  rfl

@[simp] theorem branch_zero (r k pos : ℕ) (y : Bits (k+r)) (q : Q) :
    branch nodes r k pos 0 y q = normal nodes r k pos y q := rfl

@[simp] theorem branch_succ (r k pos : ℕ) (j : Fin r) (y : Bits (k+r)) (q : Q) :
    branch nodes r k pos j.succ y q = switchAt nodes r k pos j y q := rfl

theorem switchAt_zero (r k pos : ℕ) (y : Bits (k+(r+1))) (q : Q) (ρ : State d) :
    (switchAt nodes (r+1) k pos 0 y q).run ρ =
      (((nodes pos (k+r) q).recordThenRewind).run ρ).bind fun
        | (none,σ) => PMF.pure (none,σ)
        | (some (row,b,next,z),σ) => (prepend row b (normal nodes r k (pos+1) (Fin.tail z) next)).run σ := by
  rw [switchAt,Fin.cases_zero,Program.run_continueWith]
  apply congrArg (PMF.bind _)
  funext p
  rcases p with ⟨_ | ⟨row,b,next,z⟩,σ⟩
  · exact Program.run_pure _ _
  · rfl

end Strategy

section Native

open NativeSenderOpening CHVPrefixExecution CHVQueryStrategy OperationalPooledCHV PublicHashKey
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {nativeNormal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n nativeNormal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "N₀" => X.recorder.circuit
local notation "pivots₀" => (TreeSourceExtraction.pivots n (d n))
local notation "width₀" => (ThresholdParameters.output n 0)

private abbrev Context := (Schedule (normal := nativeNormal) c j context).Context

private def targetFor {w m : ℕ} (a : Fin (m+1)) (y : Bits (w+m)) :
    Bits ((w+(m-a.val))+a.val) := fun i =>
  y (Fin.cast (by rw [Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)]) i)

def nativeNode (pick : Pick X) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
    (pos w : ℕ) (q : Coord X) : Node (Coord X) (N₀).memory pos w q :=
  let P := CHVCoherentRow.rowProgram N₀ ((ExchangeGrammar.rule I.wire f).valid n)
    (CHVWireOracle.selectedOffset X c j pick) pos w q
  ⟨rewind P η ηpos ηupper,recordThenRewind P η ηpos ηupper⟩

/-- A concrete `StoppedQueries` implementation. Its only numerical
parameters are the cut depth and the paper's mixture coin. -/
def nativeStopped (a : Fin (pivots₀+1)) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :
    StoppedQueries X c j context := fun v pick q =>
  OwfCommit.CHVSourceInput.reportMap
    (choose (nativeNode X c j pick η ηpos ηupper) a.val (width₀+(pivots₀-a.val)) 0
      (targetFor a (CHVPrefixExecution.target (b := b) c j context v)) q)
    (Option.map fun p => ⟨a,p⟩)

theorem nativeStopped_depth (a : Fin (pivots₀+1)) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
    (v : Context (nativeNormal := nativeNormal) c j context) (pick : Pick X) (q : Coord X)
    (o : (nativeStopped X c j context a η ηpos ηupper v pick q).Path) (s : Stop X)
    (h : (nativeStopped X c j context a η ηpos ηupper v pick q).report o = some s) : s.1 = a := by
  change Option.map _ _ = some s at h
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- The honest tail length in CHV Equation (19). -/
def tailLength (m : ℕ) (B ε : ℝ) : ℕ := min m ⌈Real.log (B/ε) / Real.log 2⌉₊

def prefixDepth (m : ℕ) (B ε : ℝ) : Fin (m+1) :=
  ⟨m-tailLength m B ε,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem prefixDepth_tail (m : ℕ) (B ε : ℝ) : m-(prefixDepth m B ε).val = tailLength m B ε := by
  exact Nat.sub_sub_self (min_le_left _ _)

/-- Install the paper's public cut and mixture coin in the one concrete
pre-tail sender program. -/
def paperStopped (B ε θ : ℝ) (θpos : 0 < θ) (θupper : θ ≤ 1/2)
    (widthPos : 0 < ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n)) :
    StoppedQueries X c j context :=
  let q := width₀+pivots₀
  have hq : 0 < (q : ℝ) := by exact_mod_cast widthPos
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast widthPos
  nativeStopped X c j context (prefixDepth pivots₀ B ε) (θ / q) (div_pos θpos hq)
    ((div_le_self θpos.le hq').trans θupper)

abbrev nativeQueries (a : Fin (pivots₀+1)) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :=
  CHVQueryStrategy.queries X c j context (nativeStopped X c j context a η ηpos ηupper)

theorem native_observed_eq (a : Fin (pivots₀+1)) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
    (v : Context (nativeNormal := nativeNormal) c j context) :
    CHVPrefixExecution.observed X c j context (nativeQueries X c j context a η ηpos ηupper) v =
      ((CHVQueryStrategy.stoppedObservation X c j context
        (nativeStopped X c j context a η ηpos ηupper) v) true).toReal :=
  CHVQueryStrategy.observed_eq X c j context (nativeStopped X c j context a η ηpos ηupper) v

end Native

end
end OwfCommit.CHVIdealStrategy
