import OwfCommit.Recording.TrialSubspace.Base

/-! Alternating projective tests with a deterministic depth budget. A
successful cleanup idles for the unused rounds. All histories are kept
until the score has been read. -/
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

open private OwfCommit.RecorderInstrument.follow OwfCommit.RecorderInstrument.keepLabel
  from OwfCommit.Recording.RecorderInstrument

variable {d D k t : ℕ}

def ticks (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => t + ticks t n

def cleanupTicks (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => t + (t + cleanupTicks t n)

theorem ticks_eq (t n : ℕ) : ticks t n = n*t := by
  induction n <;> simp_all [ticks, Nat.succ_mul, Nat.add_comm]

theorem cleanupTicks_eq (t n : ℕ) : cleanupTicks t n = 2*n*t := by
  induction n with
  | zero => simp [cleanupTicks]
  | succ n ih => rw [cleanupTicks, ih]; ring

def alternating : (n : ℕ) → Run Bool D k t → Run Bool D k t →
    Run (Fin n → Bool) D k (ticks t n)
  | 0, _, _ => idle (fun k => k.elim0)
  | n+1, P, Q => seq P fun b => changeLabel (alternating n Q P) (fun h => Fin.cons b h)

def clear (P Q : Run Bool D k t) : (n : ℕ) → Bool → Run Unit D k (cleanupTicks t n)
  | 0, _ => idle ()
  | _+1, true => idle ()
  | n+1, false => seq P fun _ => seq Q (clear P Q n)

def restore (P Q : Run Bool D k t) (fuel : ℕ) : Run Unit D k (t + cleanupTicks t fuel) :=
  seq P (clear Q P fuel)

def scoredTicks (t pairs : ℕ) := ticks t (2*(pairs+1)) + cleanupTicks t (pairs+1)

def scored (P Q : Run Bool D k t) (pairs : ℕ) :
    Run (Fin (2*(pairs+1)) → Bool) D k (scoredTicks t pairs) :=
  seq (alternating (2*(pairs+1)) P Q) fun h =>
    changeLabel (clear P Q (pairs+1) (h ⟨2*(pairs+1)-1,by omega⟩)) fun _ => h

variable (e : Fin d ↪ Fin D) (P Q : Run Bool D k t) {A B : Projection d}
  (hP : Exact e P.plan t A.instrument) (hQ : Exact e Q.plan t B.instrument)
include hP hQ

theorem alternating_exact (n : ℕ) :
    Exact e (alternating n P Q).plan (ticks t n) (alternation n A B) := by
  induction n generalizing P Q A B with
  | zero => exact idle_exact e (fun k : Fin 0 => k.elim0)
  | succ n ih =>
    exact follow_exact e P (fun _ => alternating n Q P) (fun b h => (Fin.cons b h : Fin (n+1) → Bool))
      (J := fun _ => alternation n B A) hP (fun _ => ih Q P hQ hP)

theorem clear_exact (n : ℕ) (b : Bool) :
    Exact e (clear P Q n b).plan (cleanupTicks t n) (cleanup A B n b) := by
  induction n generalizing b with
  | zero => exact idle_exact e ()
  | succ n ih =>
    cases b with
    | true => exact idle_exact e ()
    | false =>
      exact seq_exact e P (fun _ => seq Q (clear P Q n)) (J := fun _ => thenBranch B.instrument (cleanup A B n)) hP
        (fun _ => seq_exact e Q (clear P Q n) (J := cleanup A B n) hQ ih)

theorem restore_exact (fuel : ℕ) :
    Exact e (restore P Q fuel).plan (t + cleanupTicks t fuel) (restoreWork A B fuel) :=
  seq_exact e P (clear Q P fuel) (J := cleanup B A fuel) hP (clear_exact e Q P hQ hP fuel)

theorem scored_exact (pairs : ℕ) :
    Exact e (scored P Q pairs).plan (scoredTicks t pairs) (workEstimator A B pairs) :=
  follow_exact e (alternating (2*(pairs+1)) P Q)
    (fun h => clear P Q (pairs+1) (h ⟨2*(pairs+1)-1,by omega⟩)) (fun h _ => h)
    (J := fun h => cleanup A B (pairs+1) (h ⟨2*(pairs+1)-1,by omega⟩))
    (alternating_exact e P Q hP hQ _) (fun _ => clear_exact e P Q hP hQ _ _)

end
end OwfCommit.TrialSubspace
