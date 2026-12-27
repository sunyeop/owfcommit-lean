import OwfCommit.Recording.TrialSubspace.Align
import OwfCommit.Recording.TrialSubspace.Equivalent

/-! Transport all four coherent components through finite cleanup on a
slot whose hidden sender workspace may already be entangled. -/
namespace OwfCommit.TrialSubspace.Bank

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open HeavyWorkspaceSender (Layout instrument)
open InstrumentDilation (embed workspace)
open TrialDilation (readLabel)
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {d w : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]

open private OwfCommit.TrialSubspace.good_part OwfCommit.TrialSubspace.coefficient
  OwfCommit.TrialSubspace.observed_part OwfCommit.TrialSubspace.difference from OwfCommit.Recording.TrialSubspace.Relation

variable {L : Layout d w} {J : Instrument X d} {K : Instrument X L.dim} {f : Option X → Z}

def Cross (L : Layout d w) (J : Instrument X d) (K : Instrument X L.dim)
    (f : Option X → Z) (I : Instrument Y (localDim J)) (I' : Instrument Y (localDim K))
    (p : Y → Bool) (M : Operator (localDim I)) (N : Operator (localDim I')) : Prop :=
  ∀ b c, Rel L J K f ((part I p b)ᴴ * M * part I p c)
    ((part I' p b)ᴴ * N * part I' p c)

variable {I : Instrument Y (localDim J)} {I' : Instrument Y (localDim K)}
    {p : Y → Bool} {M : Operator (localDim I)} {N : Operator (localDim I')}

theorem Cross.left (h : Cross L J K f I I' p M N) (c : Bool) :
    Rel L J K f ((init I)ᴴ * M * part I p c) ((init I')ᴴ * N * part I' p c) := by
  rw [← part_add I p, ← part_add I' p, Matrix.conjTranspose_add, Matrix.conjTranspose_add]
  simp only [Matrix.add_mul]
  exact (h true c).add (h false c)

theorem Cross.right (h : Cross L J K f I I' p M N) (b : Bool) :
    Rel L J K f ((part I p b)ᴴ * M * init I) ((part I' p b)ᴴ * N * init I') := by
  rw [← part_add I p, ← part_add I' p, Matrix.mul_add, Matrix.mul_add]
  exact (h b true).add (h b false)

theorem Cross.input (h : Cross L J K f I I' p M N) :
    Rel L J K f ((init I)ᴴ * M * init I) ((init I')ᴴ * N * init I') := by
  have hh := (h.left true).add (h.left false)
  rw [← Matrix.mul_add, ← Matrix.mul_add, part_add, part_add] at hh
  exact hh

private theorem rotate {n m : ℕ} (F G : Matrix (Fin n) (Fin m) ℂ) (A M : Operator n) :
    Fᴴ * (Aᴴ * M * A) * G = (A * F)ᴴ * M * (A * G) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem Cross.good_branch (h : Cross L J K f I I' p M N) (x : Bool) :
    Cross L J K f I I' p (((good I p).outcome x)ᴴ * M * (good I p).outcome x)
      (((good I' p).outcome x)ᴴ * N * (good I' p).outcome x) := by
  intro b c
  rw [rotate, rotate]
  simp only [OwfCommit.TrialSubspace.good_part]
  by_cases xb : x = b
  · rw [ite_eq_left xb, ite_eq_left xb]
    by_cases xc : x = c
    · rw [ite_eq_left xc, ite_eq_left xc]
      exact h b c
    · rw [ite_eq_right xc, ite_eq_right xc, Matrix.mul_zero, Matrix.mul_zero]
      exact rel_zero
  · rw [ite_eq_right xb, ite_eq_right xb, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    exact rel_zero

variable {P : Projection (localDim J)} {Q : Projection (localDim K)}

theorem Cross.observed_branch (h : Cross L J K f I I' p M N)
    (one : Cross L J K f I I' p 1 1) (q : Rel L J K f P.op Q.op) (x : Bool) :
    Cross L J K f I I' p (((observed I P).outcome x)ᴴ * M * (observed I P).outcome x)
      (((observed I' Q).outcome x)ᴴ * N * (observed I' Q).outcome x) := by
  intro b c
  have left : Rel L J K f (OwfCommit.TrialSubspace.coefficient I p P b)ᴴ
      (OwfCommit.TrialSubspace.coefficient I' p Q b)ᴴ := by
    simp only [OwfCommit.TrialSubspace.coefficient, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, P.adjoint, Q.adjoint]
    simpa only [Matrix.mul_one] using (one.right b).mul q
  have right : Rel L J K f (OwfCommit.TrialSubspace.coefficient I p P c)
      (OwfCommit.TrialSubspace.coefficient I' p Q c) := by
    simpa only [Matrix.mul_one, OwfCommit.TrialSubspace.coefficient] using q.mul (one.left c)
  rw [rotate, rotate]
  cases x with
  | false =>
    simp only [Projection.outcome, Bool.false_eq_true, ite_false, Matrix.sub_mul,
      Matrix.one_mul, OwfCommit.TrialSubspace.observed_part, OwfCommit.TrialSubspace.difference]
    exact ((h b c).sub ((h.right b).mul right)).sub
      ((left.mul (h.left c)).sub ((left.mul h.input).mul right))
  | true =>
    have fixed {m n : ℕ} (D : Matrix (Fin n) (Fin m) ℂ) (M : Operator n) (K L : Operator m) :
        (D*K)ᴴ * M * (D*L) = Kᴴ * (Dᴴ * M * D) * L := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [Projection.outcome, ite_true, OwfCommit.TrialSubspace.observed_part, fixed]
    exact (left.mul h.input).mul right

theorem cross_good (A : Bool → Operator (localDim I)) (B : Bool → Operator (localDim I'))
    (h : ∀ b, Cross L J K f I I' p (A b) (B b)) :
    Cross L J K f I I' p (ipull (good I p).instrument A) (ipull (good I' p).instrument B) := by
  intro b c
  simp only [ipull, Projection.instrument, Fintype.sum_unique, Fintype.sum_bool,
    Matrix.mul_add, Matrix.add_mul]
  exact ((h true).good_branch true b c).add ((h false).good_branch false b c)

theorem cross_observed (one : Cross L J K f I I' p 1 1) (q : Rel L J K f P.op Q.op)
    (A : Bool → Operator (localDim I)) (B : Bool → Operator (localDim I'))
    (h : ∀ b, Cross L J K f I I' p (A b) (B b)) :
    Cross L J K f I I' p
      (ipull (observed I P).instrument A) (ipull (observed I' Q).instrument B) := by
  intro b c
  simp only [ipull, Projection.instrument, Fintype.sum_unique, Fintype.sum_bool,
    Matrix.mul_add, Matrix.add_mul]
  exact ((h true).observed_branch one q true b c).add ((h false).observed_branch one q false b c)

private theorem cross_cleanup (one : Cross L J K f I I' p 1 1)
    (q : Rel L J K f P.op Q.op) (a : Cross L J K f I I' p M N) (n : ℕ) (b : Bool) :
    Cross L J K f I I' p
      (ipull (cleanup (observed I P) (good I p) n b) (fun _ => M))
      (ipull (cleanup (observed I' Q) (good I' p) n b) (fun _ => N)) := by
  induction n generalizing b with
  | zero => simpa only [cleanup, pull_pure] using a
  | succ n ih =>
    cases b with
    | true => simpa only [cleanup, pull_pure] using a
    | false =>
      simp only [cleanup, pull_seq]
      exact cross_observed one q _ _ (fun _ => cross_good _ _ ih)

theorem cross_restore (one : Cross L J K f I I' p 1 1)
    (q : Rel L J K f P.op Q.op) (a : Cross L J K f I I' p M N) (n : ℕ) :
    Cross L J K f I I' p
      (ipull (restoreWork (good I p) (observed I P) n) (fun _ => M))
      (ipull (restoreWork (good I' p) (observed I' Q) n) (fun _ => N)) := by
  rw [restoreWork, restoreWork, pull_seq, pull_seq]
  exact cross_good _ _ (cross_cleanup one q a n)

end
end OwfCommit.TrialSubspace.Bank
