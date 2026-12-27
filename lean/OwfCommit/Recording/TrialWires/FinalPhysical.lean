import OwfCommit.Recording.TrialWires.FinalServe
import OwfCommit.Recording.TrialSubspace.Words

/-! A terminal decoder needs to agree with the logical readout only
on occupied basis columns. No test for membership in a Kraus-tag
image is required in the generated controller. -/
namespace OwfCommit.TrialWireFinalPhysical

open ClassicalInteraction Matrix FiniteGateSet MeasuredProgramPlan RepairOperation TrialSubspace
open CandidateCheck (score FirstExact LastExact)
open TrialWireReport (state)
open TrialWireFinalRead (full full_score slice decode decoded code)
open TrialWireFinalScheme (finalRun beginRun healRun)
open TrialWireFinalFirst (first_exact_read)
open TrialWireMeasure (restrict)
open TrialDilation (forward)
open UniformEstimateRepair (repair damage)
open SourceStopExecution.Recorder (Record)
open TrialSubspace.Emit (read_serves Decoder Routed)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open ResponseSamplerData (Serves)
open MeasuredProgramSpec (record)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

abbrev whole (p : ℕ) := Function.Embedding.refl (Fin (2^p))

variable {X Y α : Type} [Fintype X] [Fintype Y] {d p k indices fingerprints : ℕ}

def sample (f : Bits p → Option α) := fun x : Fin (2^p) => f (state x)

theorem sample_decode (f : Bits p → Option α) (v : Bits p) :
    decode (whole p) (sample f) v = f v := by
  have e : code (whole p) (basis p v) = v := (basis p).symm_apply_apply v
  have h := decoded (whole p) (sample f) (basis p v)
  rw [e] at h
  exact h.trans (congrArg f e)

theorem restricted_score (a : Fin d ↪ Fin (2^p)) (f : Bits p → Option α)
    (out : Fin d → Option α) (time : p ≤ k) (correct : ∀ i, f (state (a i)) = out i)
    (test : Option α → Bool) :
    (eval (full (whole p) (sample f) time).plan 1 []
      (fun z => if test z then 1 else 0)).submatrix a a = score test out := by
  have h : eval (full (whole p) (sample f) time).plan 1 []
      (fun z => if test z then 1 else 0) = score test (sample f) :=
    full_score (whole p) (sample f) time test
  rw [h]
  ext i j : 1
  simp only [Matrix.submatrix_apply,score,Matrix.diagonal_apply,a.injective.eq_iff,
    sample,correct]

variable (J : Instrument X d) (I : Instrument Y (localDim J))
    (read : Fin (localDim J) → Record indices fingerprints) (accept : Y → Bool)
    (e : Fin d ↪ Fin (2^p)) (a : Fin (localDim J) ↪ Fin (2^p))
    (b : Fin (localDim I) ↪ Fin (2^p)) (C : Components (Record indices fingerprints) (2^p) k)
    (target : Fin indices → Bool) (out : Fin (localDim J) → Option α)
    (fuel : ℕ) (time : p ≤ k)
    (f : Bits p → Option α) (correct : ∀ i, f (state (a i)) = out i)
    (h : Valid J I read accept e a b C)

include correct h

theorem first :
    FirstExact J read (fun z => repair I (damage (forward J) read z) accept fuel)
      target out (slice e) (beginRun (whole p) (sample f) C target fuel time).plan
      (TrialWireFinalFirst.duration (repairTicks 3 1 1 fuel)) := by
  refine first_exact_read J read _ target out e a C.trial C.read (healRun C fuel)
    C.eraseTrial h.trial ?_ h.eraseTrial _ (restricted_score a f out time correct) h.blankJ h.coarse
  intro z
  exact healLive_exact I a b (goodTest C) (observedCheck C z) C.estimate C.eraseEstimate
    _ accept fuel h.blankI (good_exact I b accept C.estimate C.test h.estimate h.test)
    (observedCheck_exact J I read accept e a b C h z) h.estimate h.eraseEstimate

theorem last :
    LastExact J out (slice e) (finalRun (whole p) (sample f) C time).plan 2 := by
  intro test _
  change (eval (TrialSubspace.seq C.trial (fun _ => full (whole p) (sample f) time)).plan
    (1+1) [] (fun z => if test z then 1 else 0)).submatrix e e = _
  rw [eval_seq,restrict J e a h.blankJ,h.trial,gate_pull,restricted_score a f out time correct]

omit correct h

section
variable {T : Type} {r q m w : T → ℕ} {u : T → Word}
    {answer : ∀ x, Bits (q x) → Option (Bits (w x))}

theorem full_serves (fit : Fits r u) (Q : Computes r u (digits q)) (M : Computes r u (digits m))
    (room : ∀ x, q x ≤ m x) (A : Decoder r u answer (fun _ => record)) :
    Serves r u (fun x => (full (whole (q x)) (sample (answer x)) (room x)).plan)
      (fun _ => 1) (fun _ => record) := by
  have address : Routed r u (fun x => Function.Embedding.refl (Fin (q x))) :=
    GateArithmeticTable.index fit Q
  have codes : Decoder r u
      (fun x => decode (whole (q x)) (sample (answer x))) (fun _ => record) := by
    intro S s v a b G B
    simp only [sample_decode]
    exact A a b G B
  exact read_serves room fit Q Q M address codes

end
end
end OwfCommit.TrialWireFinalPhysical
