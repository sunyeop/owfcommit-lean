import OwfCommit.Recording.TrialSubspace.Frame

/-! Four cross terms, including coherences between accepted and rejected
components, are preserved by each measurement in the repair loop. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d : ℕ} {X : Type} [Fintype X] (I J : Instrument X d) (p : X → Bool)

def Same : Prop := ∀ E, ipull I E = ipull J E

def Agree (M : Operator (localDim I)) (N : Operator (localDim J)) : Prop :=
  ∀ b c, (part I p b)ᴴ * M * part I p c = (part J p b)ᴴ * N * part J p c

variable {I J p} {M : Operator (localDim I)} {N : Operator (localDim J)}

theorem Same.exit (h : Same I J) (p : X → Bool) (A : Operator d) :
    Agree I J p (exitEffect I A) (exitEffect J A) := by
  intro b c
  rw [part_exit, part_exit, h _]

theorem Same.one (h : Same I J) (p : X → Bool) : Agree I J p 1 1 := by
  simpa only [exit_one] using h.exit p 1

theorem Agree.left (h : Agree I J p M N) (c : Bool) :
    (init I)ᴴ * M * part I p c = (init J)ᴴ * N * part J p c := by
  rw [← part_add I p, ← part_add J p, Matrix.conjTranspose_add, Matrix.conjTranspose_add]
  simp only [Matrix.add_mul, h true c, h false c]

theorem Agree.right (h : Agree I J p M N) (b : Bool) :
    (part I p b)ᴴ * M * init I = (part J p b)ᴴ * N * init J := by
  rw [← part_add I p, ← part_add J p, Matrix.mul_add, Matrix.mul_add, h b true, h b false]

theorem Agree.input (h : Agree I J p M N) :
    (init I)ᴴ * M * init I = (init J)ᴴ * N * init J := by
  calc
    _ = (init I)ᴴ * M * (part I p true + part I p false) := by rw [part_add]
    _ = (init J)ᴴ * N * (part J p true + part J p false) := by
      rw [Matrix.mul_add, Matrix.mul_add, h.left true, h.left false]
    _ = _ := by rw [part_add]

private theorem good_part (I : Instrument X d) (p : X → Bool) (x b : Bool) :
    (good I p).outcome x * part I p b =
      if x = b then part I p b else 0 := by
  let P := good I p
  have test : P.outcome x * P.outcome b = if x = b then P.outcome b else 0 := by
    by_cases h : x = b
    · subst x
      simpa using P.outcome_idem b
    · cases x <;> cases b <;> simp_all [Projection.outcome, Matrix.mul_sub, Matrix.sub_mul, P.idem]
  rw [part, ← Matrix.mul_assoc, test]
  split <;> simp [P]

theorem Agree.good_branch (h : Agree I J p M N) (x : Bool) :
    Agree I J p (((good I p).outcome x)ᴴ * M * (good I p).outcome x) (((good J p).outcome x)ᴴ * N * (good J p).outcome x) := by
  intro b c
  have rotate {n : ℕ} (F G : Matrix (Fin n) (Fin d) ℂ) (A M : Operator n) :
      Fᴴ * (Aᴴ * M * A) * G = (A * F)ᴴ * M * (A * G) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [rotate, rotate, good_part, good_part, good_part, good_part]
  split_ifs <;> simp [h b c]

private def coefficient (I : Instrument X d) (p : X → Bool) (P : Projection d) (b : Bool) :
    Operator d := P.op * ((init I)ᴴ * part I p b)

private theorem coeff_eq (h : Same I J) (p : X → Bool) (P : Projection d) (b : Bool) :
    coefficient I p P b = coefficient J p P b := by
  have aux := (h.one p).left b
  simp only [Matrix.mul_one] at aux
  rw [coefficient, coefficient, aux]

private theorem observed_part (I : Instrument X d) (p : X → Bool) (P : Projection d) (b : Bool) :
    (observed I P).op * part I p b = init I * coefficient I p P b := by
  simp only [observed, coefficient, Matrix.mul_assoc]

private theorem difference {n : ℕ} (F G B : Matrix (Fin n) (Fin d) ℂ)
    (M : Operator n) (K L : Operator d) :
    (F - B*K)ᴴ * M * (G - B*L) =
      (Fᴴ * M * G - (Fᴴ * M * B) * L) -
      (Kᴴ * (Bᴴ * M * G) - Kᴴ * (Bᴴ * M * B) * L) := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

theorem Agree.observed_branch (h : Agree I J p M N) (g : Same I J) (P : Projection d) (x : Bool) :
    Agree I J p (((observed I P).outcome x)ᴴ * M * (observed I P).outcome x)
      (((observed J P).outcome x)ᴴ * N * (observed J P).outcome x) := by
  intro b c
  have rotate {n : ℕ} (F G : Matrix (Fin n) (Fin d) ℂ) (A M : Operator n) :
      Fᴴ * (Aᴴ * M * A) * G = (A * F)ᴴ * M * (A * G) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [rotate, rotate]
  cases x with
  | false =>
    simp only [Projection.outcome, Bool.false_eq_true, ite_false, Matrix.sub_mul,
      Matrix.one_mul, observed_part, difference, coeff_eq g, h b c, h.left c, h.right b, h.input]
  | true =>
    have fixed {n : ℕ} (D : Matrix (Fin n) (Fin d) ℂ) (M : Operator n) (K L : Operator d) :
        (D*K)ᴴ * M * (D*L) = Kᴴ * (Dᴴ * M * D) * L := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [Projection.outcome, ite_true, observed_part, fixed, coeff_eq g, h.input]

theorem good_pull (A : Bool → Operator (localDim I)) (B : Bool → Operator (localDim J))
    (ha : ∀ b, Agree I J p (A b) (B b)) :
    Agree I J p (ipull (good I p).instrument A) (ipull (good J p).instrument B) := by
  intro b c
  simp only [ipull, Projection.instrument, Fintype.sum_unique, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (ha x).good_branch x b c

theorem observed_pull (P : Projection d) (g : Same I J)
    (A : Bool → Operator (localDim I)) (B : Bool → Operator (localDim J))
    (ha : ∀ b, Agree I J p (A b) (B b)) :
    Agree I J p (ipull (observed I P).instrument A) (ipull (observed J P).instrument B) := by
  intro b c
  simp only [ipull, Projection.instrument, Fintype.sum_unique, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (ha x).observed_branch g P x b c

end
end OwfCommit.TrialSubspace
