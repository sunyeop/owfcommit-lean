import OwfCommit.Recording.TrialWires.Valid

/-! Evaluating a measured dilation on a blank slot gives the original
instrument, including the complete postmeasurement state. -/
namespace OwfCommit.TrialWireMeasure

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation TrialSubspace
open TrialDilation (init forward forward_initialized)
open RecorderInstrument (applyGate)
open InstrumentDilation (coordinate Record embed embed_coordinate)
open scoped Classical

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type} [Fintype Y] [Nonempty Y] {d D m : ℕ} (E : Instrument Y d)

def outcome (r : Record E) : Y := (r.map Sigma.fst).getD (Classical.arbitrary Y)

theorem measured (M : Operator (localDim E)) (B : Y → Operator d)
    (h : ∀ i j r s, M (coordinate E (i,r)) (coordinate E (j,s)) =
      if r = s then B (outcome E r) i j else 0) :
    (embed E)ᴴ * M * embed E = ipull E B := by
  have right (i j : Fin d) (r : Record E) :
      (M * embed E) (coordinate E (i,r)) j =
        ∑ z, B (outcome E r) i z * embed E (coordinate E (z,r)) j := by
    rw [Matrix.mul_apply,← (coordinate E).sum_comp,Fintype.sum_prod_type]
    simp [h,ite_mul]
  ext i j : 1
  rw [Matrix.mul_assoc,Matrix.mul_apply,← (coordinate E).sum_comp]
  let term (z : Fin d) (r : Record E) :=
    star (embed E (coordinate E (z,r)) i) * (M * embed E) (coordinate E (z,r)) j
  change (∑ x : Fin d × Record E, term x.1 x.2) = _
  rw [Fintype.sum_prod_type_right' term,Fintype.sum_option,Fintype.sum_sigma]
  simp only [term,right,embed_coordinate,star_zero,zero_mul,Finset.sum_const_zero,zero_add,
    ipull,Matrix.sum_apply,Matrix.mul_assoc,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rfl

omit [Nonempty Y] in
theorem restrict (e : Fin d ↪ Fin D) (a : Fin (localDim E) ↪ Fin D)
    (placed : ∀ i, a (blank E i) = e i) (M : Operator D) :
    M.submatrix e e = compress E (M.submatrix a a) := by
  ext i j : 1
  simp only [compress,Matrix.submatrix_apply,placed]

theorem exact (e : Fin d ↪ Fin D) (a : Fin (localDim E) ↪ Fin D)
    (placed : ∀ i, a (blank E i) = e i)
    (F : Run Unit D m 1) (P : Run Y D m 1)
    (hf : Exact a F.plan 1 (applyGate (forward E)))
    (hp : ∀ (B : Y → Operator D) i j r s,
      eval P.plan 1 [] B (a (coordinate E (i,r))) (a (coordinate E (j,s))) =
        if r = s then B (outcome E r) (e i) (e j) else 0) :
    Exact e (TrialSubspace.seq F (fun _ => P)).plan 2 E := by
  intro B
  change (eval (TrialSubspace.seq F (fun _ => P)).plan (1+1) [] B).submatrix e e = _
  rw [eval_seq,restrict E e a placed,hf,gate_pull,← blank_compress]
  let M := (eval P.plan 1 [] B).submatrix a a
  have prod : (init E)ᴴ *
      ((forward E : Operator (localDim E))ᴴ * M * (forward E : Operator (localDim E))) * init E =
      (embed E)ᴴ * M * embed E := by
    rw [← forward_initialized]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [prod]
  exact measured E M _ (hp B)

end
end OwfCommit.TrialWireMeasure
