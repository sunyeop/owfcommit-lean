import OwfCommit.Recording.TrialWires.Measure
import OwfCommit.Recording.TrialWires.Copy
import OwfCommit.Extraction.CandidateCheck.Local

/-! A terminal basis measurement can report an arbitrary classical
function. Its effect is the pullback of that function's diagonal test. -/
namespace OwfCommit.TrialWireFinalRead

open ClassicalInteraction Matrix FiniteGateSet MeasuredProgramPlan RepairOperation TrialSubspace
open TrialWireCopy (copy copy_length copied)
open TrialWireReport (word state reports short)
open TrialWireMeasure (restrict)
open CandidateCheck (score LastExact)
open TrialDilation (forward)
open RecorderInstrument (applyGate)
open scoped Classical

noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {d D q k : ℕ} {α X : Type} [Fintype X]

def slice (e : Fin d ↪ Fin D) : Operator D →ₗ[ℂ] Operator d where
  toFun M := M.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (a : Fin d ↪ Fin (2^q)) (answer : Fin d → Option α)

def code : Fin d ↪ Bits q := a.trans (basis q).symm.toEmbedding

def decode (x : Bits q) : Option α :=
  if h : x ∈ Set.range (code a) then answer h.choose else none

theorem decoded (i : Fin d) : decode a answer (code a i) = answer i := by
  have h : code a i ∈ Set.range (code a) := ⟨i,rfl⟩
  rw [decode,dite_eq_left h,(code a).injective h.choose_spec]

def allBits (q : ℕ) := copy (Function.Embedding.refl (Fin q))

theorem small (time : q ≤ k) : Short k (word (allBits q)) :=
  short _ time ((copy_length _).trans_le time)

def full (time : q ≤ k) : Run (Option α) (2^q) k 1 :=
  step (word (allBits q)) (small time) (decode a answer)

theorem reads : Reports (word (allBits q)) a a (code a) := by
  apply reports
  intro i
  rw [allBits,copied]
  rfl

theorem full_score (time : q ≤ k) (test : Option α → Bool) :
    (eval (full a answer time).plan 1 [] (fun z => if test z then 1 else 0)).submatrix a a =
      score test answer := by
  ext i j : 1
  change eval (step (word (allBits q)) (small time) (decode a answer)).plan 1 []
      (fun z => if test z then 1 else 0) (a i) (a j) = _
  rw [report_entry _ _ _ a a (code a) (reads a)]
  change (if code a i = code a j then
    (if test (decode a answer (code a i)) then (1 : Operator (2^q)) else 0) (a i) (a j)
      else 0) = _
  simp only [decoded,(code a).injective.eq_iff]
  by_cases e : i = j
  · subst j
    cases h : test (answer i) <;> simp [score,h]
  · simp [e,score]

variable (J : Instrument X d) (e : Fin d ↪ Fin (2^q))
    (f : Fin (localDim J) ↪ Fin (2^q)) (out : Fin (localDim J) → Option α)
    (F : Run Unit (2^q) k 1)

def last (f : Fin D ↪ Fin (2^q)) (out : Fin D → Option α)
    (F : Run Unit (2^q) k 1) (time : q ≤ k) : Run (Option α) (2^q) k 2 :=
  TrialSubspace.seq F (fun _ => full f out time)

theorem last_exact (time : q ≤ k) (placed : ∀ i, f (blank J i) = e i)
    (hf : Exact f F.plan 1 (applyGate (forward J))) :
    LastExact J out (slice e) (last f out F time).plan 2 := by
  intro test _
  change (eval (TrialSubspace.seq F (fun _ => full f out time)).plan (1+1) []
    (fun z => if test z then 1 else 0)).submatrix e e = _
  rw [eval_seq,restrict J e f placed,hf,gate_pull,full_score]

end
end OwfCommit.TrialWireFinalRead
