import OwfCommit.Extraction.NativeIHSource

/-!
# Replay of two interactive hashing openings

Fix the sampled schedule and pair of slots. Matching the joint readouts, including the two
positivity flags, after averaging over the public context suffices to recover the recorder's
pair probability.
-/
namespace OwfCommit.NativeIHRecordedReplay

open NativeIHSource NativeSourcePair SourceStopExecution SourceStopExecution.Recorder
open scoped Classical
noncomputable section

variable {Θ State : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}
  (P : Program Θ State u m k T sites padded d estimates seeds indices fingerprints)
  [Nonempty (Fin T)] [Nonempty (Fin padded)] [Nonempty (Fin seeds)]

/-- Keep the joint raw observations and their analysis-only positive
indices. A different compatible heavy list may change positivity on the
same observed fingerprint, so the two positive flags are part of the law. -/
structure Records (seeds indices fingerprints : ℕ) where
  first : Observed seeds indices fingerprints
  last : Observed seeds indices fingerprints
  firstPositive : Option ℕ
  lastPositive : Option ℕ

def Records.score (p : Records seeds indices fingerprints) : Bool :=
  decide (p.firstPositive ≠ none ∧ p.lastPositive ≠ none ∧ p.firstPositive ≠ p.lastPositive)

def Records.abort : Records seeds indices fingerprints := ⟨none,none,none,none⟩

def record {Image : Type} (R : Operations sites padded d estimates seeds indices fingerprints Image)
    (c : Fin padded) (a b : Observed seeds indices fingerprints) : Records seeds indices fingerprints :=
  ⟨a,b,R.positiveObserved c a,R.positiveObserved c b⟩

/-- Fix only the already sampled classical choice, then run the actual
preparation, IH conversation and both selected openings. -/
def runAt (θ : Θ) (c : Choice T sites padded) : PMF (Option P.PairSample) :=
  ((P.prepare θ c).map (Option.map fun s => ((θ,c),s))).bind P.afterPrefix

theorem jointAt_choices (θ : Θ) :
    P.jointAt θ = (sampleChoice T sites padded).bind fun
      | none => PMF.pure none
      | some c => runAt P θ c := by
  rw [Program.jointAt, Program.beforeIHAt, PMF.bind_bind]
  congr 1
  funext choice
  cases choice <;> simp [runAt, Program.afterPrefix]

def liveReadout : Option P.PairSample → Records seeds indices fingerprints
  | none => Records.abort
  | some s =>
    let R := s.operations P
    let c := s.control.2.source
    record R c (Operations.observed s.run.first) (terminalRead R c s.run.last)

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] [Nonempty (Fin seeds)] in
theorem liveReadout_score : Records.score ∘ liveReadout P = P.score := by
  funext answer
  cases answer with
  | none => simp [liveReadout, Records.abort, Records.score, Program.score]
  | some s =>
    dsimp only [Function.comp_apply, liveReadout, Records.score, record, Program.score]
    exact decide_eq_decide.mpr (s.positive_iff_native P).symm

variable {e : ℕ} {Image : Type} (R : Operations sites padded e estimates seeds indices fingerprints Image)
  (start : Memory e)

/-- Project the original recorder on the identical forced source tape. -/
def recordedAt (c : Choice T sites padded) : PMF (Records seeds indices fingerprints) :=
  (R.kernel.logged.run (start,[]) T c.schedule).map fun out =>
    record R c.source (Operations.observed (out c.slots.1)) (Operations.observed (out c.slots.2))

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
theorem recordedAt_score (c : Choice T sites padded) :
    (recordedAt R start c).map Records.score =
      (R.kernel.logged.run (start,[]) T c.schedule).map fun out =>
        decide (SourceRecordCounting.DistinctPair
          (SourceStopExecution.trace (sites := sites) R.positive c.schedule out)
          c.slots.1 c.slots.2) := by
  rw [recordedAt, PMF.map_comp]
  congr 1
  funext out
  dsimp only [Function.comp_apply, Records.score, record]
  exact decide_eq_decide.mpr (pairGood_iff_distinct R c.schedule out c.slots.1 c.slots.2
    c.source c.ordered c.real c.schedule_first c.schedule_last)

/-- The recorded experiment uses precisely the same sampled public choice
as the pre-IH implementation. -/
theorem sampledPair_choices :
    R.sampledPair start T = (sampleChoice T sites padded).bind fun
      | none => PMF.pure false
      | some c => (recordedAt R start c).map Records.score := by
  unfold Operations.sampledPair sampleChoice
  simp only [PMF.bind_bind]
  congr 1
  funext ij
  congr 1
  funext c
  by_cases h : ij.1 < ij.2 ∧ c.val < sites
  · simp only [ite_eq_left h, dite_eq_left h, PMF.bind_map, Function.comp_def, recordedAt_score,
      Choice.schedule]
    congr 1
  · simp [h]

/-- A sufficient replay law when each supported context separately yields
the recorded joint observations. -/
structure RecordedReplay (context : PMF Θ) : Prop where
  observations : ∀ θ, context θ ≠ 0 → ∀ c : Choice T sites padded,
    (runAt P θ c).map (liveReadout P) = recordedAt R start c

/-- Compare the actual joint coarse observations at a fixed choice, after
averaging the independent public context with its original probabilities. -/
structure MixtureReplay (context : PMF Θ) : Prop where
  observations : ∀ c : Choice T sites padded,
    (context.bind fun θ => (runAt P θ c).map (liveReadout P)) = recordedAt R start c

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
theorem RecordedReplay.toMixture {context : PMF Θ} (D : RecordedReplay P R start context) :
    MixtureReplay P R start context where
  observations c := by
    conv_rhs => rw [← PMF.bind_const context (recordedAt R start c)]
    ext o
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro θ
    by_cases h : context θ = 0
    · simp [h]
    · rw [D.observations θ h c]

private theorem scoredAt_choices (θ : Θ) :
    (P.jointAt θ).map P.score = (sampleChoice T sites padded).bind fun
      | none => PMF.pure false
      | some c => (runAt P θ c).map P.score := by
  rw [jointAt_choices, PMF.map_bind]
  congr 1
  funext c
  cases c <;> simp [PMF.pure_map, Program.score]

namespace MixtureReplay

variable {P R start} {context : PMF Θ} (D : MixtureReplay P R start context)

include D

theorem scored :
    (P.joint context).map P.score = R.sampledPair start T := by
  rw [Program.joint, PMF.map_bind]
  simp only [scoredAt_choices P]
  rw [PMF.bind_comm context (sampleChoice T sites padded), sampledPair_choices]
  congr 1
  funext choice
  cases choice with
  | none => exact PMF.bind_const _ _
  | some c =>
    have agreement := congrArg (PMF.map Records.score) (D.observations c)
    simpa only [PMF.map_bind, PMF.map_comp, liveReadout_score] using agreement

theorem pairMass :
    P.pairMass context = (R.sampledPair start T true).toReal := by
  rw [Program.pairMass, D.scored]

end MixtureReplay
end
end OwfCommit.NativeIHRecordedReplay
