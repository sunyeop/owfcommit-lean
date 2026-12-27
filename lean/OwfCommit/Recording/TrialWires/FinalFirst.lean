import OwfCommit.Recording.TrialWires.FinalRead

/-! The first public position branches only on its coarse outcome. A
matching index gets a full basis read. A valid mismatch undoes the
trial and performs the conditional repair before erasing its register. -/
namespace OwfCommit.TrialWireFinalFirst

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation TrialSubspace
open ResponseSamplerLocal (constant eval_constant)
open SourceStopExecution.Recorder (Record)
open TrialWireFinalRead (slice full full_score)
open TrialWireMeasure (restrict)
open CandidateCheck (score FirstExact piece)
open TrialDilation (forward)
open RecorderInstrument (applyGate)
open scoped Classical
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {d D q k t indices fingerprints : ℕ} {α X : Type} [Fintype X]

local notation "Z" => Record indices fingerprints

def response (test : Option α → Bool) (B : Operator D) (y : Bool × Option α) : Operator D :=
  if y.1 then B else if test y.2 then 1 else 0

def hit (P : Run (Option α) D k 1) (t : ℕ) : Run (Bool × Option α) D k (1+(t+1)) :=
  TrialSubspace.seq P fun y => idle (false,y)

def miss (F : Run Unit D k 1) (R : Run Bool D k t) (T : Run Unit D k 1) :
    Run (Bool × Option α) D k (1+(t+1)) :=
  TrialSubspace.seq F fun _ => TrialSubspace.seq R fun b => changeLabel T fun _ => (b,none)

def branch (F : Run Unit D k 1) (P : Run (Option α) D k 1)
    (R : Z → Run Bool D k t) (T : Run Unit D k 1) (target : Fin indices → Bool)
    (z : Z) : Run (Bool × Option α) D k (1+(t+1)) :=
  match z with
  | none => idle (false,none)
  | some (i,_) => if target i then hit P t else miss F (R z) T

def duration (t : ℕ) := 1+(1+(1+(t+1)))

def first (F : Run Unit D k 1) (M : Run Z D k 1) (P : Run (Option α) D k 1)
    (R : Z → Run Bool D k t) (T : Run Unit D k 1) (target : Fin indices → Bool) :
    Run (Bool × Option α) D k (duration t) :=
  TrialSubspace.seq F fun _ => TrialSubspace.seq M (branch F P R T target)

private theorem compress_sum (J : Instrument X d) {Y : Type} [Fintype Y]
    (M : Y → Operator (localDim J)) :
    compress J (∑ y, M y) = ∑ y, compress J (M y) := by
  ext i j : 1
  simp only [compress, Matrix.submatrix_apply,Matrix.sum_apply]

theorem hit_score (a : Fin d ↪ Fin (2^q)) (out : Fin d → Option α)
    (time : q ≤ k) (test : Option α → Bool) (B : Operator (2^q)) :
    (eval (hit (full a out time) t).plan (1+(t+1)) [] (response test B)).submatrix a a =
      score test out := by
  rw [hit,eval_seq]
  simp only [idle,eval_constant]
  exact full_score a out time test

variable (J : Instrument X d)
local notation "m" => localDim J
local notation "U" => (forward J : Operator m)

theorem miss_effect (e : Fin d ↪ Fin D) (a : Fin m ↪ Fin D)
    (F : Run Unit D k 1) (R : Run Bool D k t) (T : Run Unit D k 1)
    (I : Instrument Bool m) (hf : Exact a F.plan 1 (applyGate (forward J)))
    (hr : Exact a R.plan t I) (ht : Resets e a T)
    (test : Option α → Bool) (no : test none = false) (B : Operator D) :
    (eval (miss F R T).plan (1+(t+1)) [] (response test B)).submatrix a a =
      U * ipull I (fun b => extend (InstrumentDilation.workspace J)
        (if b then B.submatrix e e else 0)) * Uᴴ := by
  have inv : Exact a F.plan 1 (applyGate (star (forward J))) := by
    rw [self_reverse]
    exact hf
  rw [miss,eval_seq,inv,gate_pull,eval_seq,hr]
  simp only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
  refine congrArg (fun N => U * N * Uᴴ) (congrArg (ipull I) ?_)
  funext b
  rw [eval_changeLabel,ht]
  cases b <;> simp [response,no]

variable (read : Fin (localDim J) → Record indices fingerprints)
    (repair : Record indices fingerprints → Instrument Bool (localDim J))
    (target : Fin indices → Bool) (out : Fin (localDim J) → Option α)
    (e : Fin d ↪ Fin (2^q)) (a : Fin (localDim J) ↪ Fin (2^q))
    (F : Run Unit (2^q) k 1) (M : Run (Record indices fingerprints) (2^q) k 1)
    (R : Record indices fingerprints → Run Bool (2^q) k t) (T : Run Unit (2^q) k 1)
    (time : q ≤ k)
    (hf : Exact a F.plan 1 (applyGate (forward J)))
    (hr : ∀ z, Exact a (R z).plan t (repair z)) (ht : Resets e a T)

variable (P : Run (Option α) (2^q) k 1)
    (hp : ∀ test : Option α → Bool,
      (eval P.plan 1 [] (fun z => if test z then 1 else 0)).submatrix a a = score test out)

include hf hr ht hp in
theorem branch_piece (test : Option α → Bool) (no : test none = false)
    (B : Operator (2^q)) (z : Z) :
    let V := OwfCommit.GroupedRepair.select read z * U
    compress J (Vᴴ * (eval (branch F P R T target z).plan (1+(t+1)) []
      (response test B)).submatrix a a * V) =
        piece J read repair target out test (B.submatrix e e) z := by
  cases z with
  | none =>
    simp [branch,idle,response,no,piece,compress]
  | some pair =>
    obtain ⟨i,j⟩ := pair
    dsimp only [branch,piece]
    by_cases yes : target i = true
    · have hs : (eval (hit P t).plan (1+(t+1)) [] (response test B)).submatrix a a =
          score test out := by
        rw [hit,eval_seq]
        simp only [idle,eval_constant]
        exact hp test
      rw [ite_eq_left yes,hs,ite_eq_left yes]
    · rw [ite_eq_right yes,ite_eq_right yes,miss_effect J e a F _ T _ hf (hr _) ht test no B]
      simp only [ipull,GroupedRepair.projector,Matrix.mul_sum,Matrix.sum_mul,
        Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,compress_sum]
      rfl

include hf hr ht hp in
theorem first_exact_read (placed : ∀ i, a (blank J i) = e i) (hm : Reads a read M) :
    FirstExact J read repair target out (slice e)
      (first F M P R T target).plan (duration t) := by
  intro test no B
  change (eval (first F M P R T target).plan (1+(1+(1+(t+1)))) []
      (response test B)).submatrix e e = _
  rw [first,eval_seq,restrict J e a placed,hf,gate_pull,eval_seq,hm,
      Matrix.mul_sum,Matrix.sum_mul,compress_sum]
  apply Finset.sum_congr rfl
  intro z _
  have h := branch_piece J read repair target out e a F R T hf hr ht P hp test no B z
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc] at h ⊢
  exact h

include hf hr ht in
theorem first_exact (placed : ∀ i, a (blank J i) = e i) (hm : Reads a read M) :
    FirstExact J read repair target out (slice e)
      (first F M (full a out time) R T target).plan (duration t) :=
  first_exact_read J read repair target out e a F M R T hf hr ht (full a out time)
    (full_score a out time) placed hm

end
end OwfCommit.TrialWireFinalFirst
