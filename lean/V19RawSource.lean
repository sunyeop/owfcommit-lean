import V19GuardedTransfer

/-! The native source and root use the raw stopped log. A candidate table
computed with the heavy sets is an observation of that log in the proof. -/
namespace OwfCommit.V19RawSource

open ClassicalInteraction ProverInstruments NativeSenderOpening SourceStopExecution
open SourceStopExecution.Recorder V19SourceCapture V19SourceInstrument
open V19PrivateStopping
open scoped Classical
noncomputable section

variable {sites padded d estimates seeds indices fingerprints T : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

def withoutHeavy : Operations sites padded d estimates seeds indices fingerprints Image :=
  {R with heavy := fun _ _ => ∅}

theorem withoutHeavy_update (h : Fin sites → Fin indices → Finset Image) :
    withoutHeavy {R with heavy := h} = withoutHeavy R := rfl

variable [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]

/-- Changing the proof's heavy sets preserves the entire raw log and the
quantum posterior, even when the stopped process reports failure. -/
theorem measure_withoutHeavy (s : SourceStopExecution.Recorder.Memory d) :
    measure (T := T) (withoutHeavy R) s = V19SourceCapture.measure R s :=
  V19SourceCapture.measure_with_heavy R (fun _ _ => ∅) s

omit [Nonempty (Fin seeds)] [Nonempty (Fin padded)] in
private theorem empty_positive (c : Fin padded) (y : Outcome estimates seeds indices fingerprints) :
    (withoutHeavy R).positive c y = none := by
  rcases y with _ | ⟨e,g,(_|⟨z,fp⟩),b⟩ <;>
    simp [Operations.positive,Operations.positiveObserved,Operations.observed,withoutHeavy]

omit [Nonempty (Fin padded)] in
theorem empty_candidates (log : Records padded estimates seeds indices fingerprints) (c : Fin sites) :
    firstCandidate (withoutHeavy R) log c = none := by
  exact (withoutHeavy R).kernel.savedLog_none (empty_positive R) log c

structure Raw (T padded estimates seeds indices fingerprints : ℕ) where
  stop : Fin T
  records : Records padded estimates seeds indices fingerprints
  estimate : Option (Fin estimates)

def erase (s : Saved T padded estimates seeds indices fingerprints sites) : Raw T padded estimates seeds indices fingerprints :=
  ⟨s.stop,s.records,s.estimate⟩

def blank (s : Raw T padded estimates seeds indices fingerprints) : Saved T padded estimates seeds indices fingerprints sites :=
  ⟨s.stop,s.records,s.estimate,fun _ => none⟩

def rawLog (p : Capture T padded d estimates seeds indices fingerprints) : Raw T padded estimates seeds indices fingerprints :=
  ⟨p.stop,p.records,p.terminal.map Prod.fst⟩

def analyze (s : Raw T padded estimates seeds indices fingerprints) : Saved T padded estimates seeds indices fingerprints sites :=
  ⟨s.stop,s.records,s.estimate,firstCandidate R s.records⟩

/-- Analysis restores the true candidates on the same branch as its
returned posterior. The physical computation has access to just the raw log. -/
theorem observe (s : SourceStopExecution.Recorder.Memory d) :
    ((V19SourceCapture.measure (T := T) (withoutHeavy R) s).map
      (fun p => (analyze R (rawLog p),p.terminal.map Prod.snd))) =
      (handoff R s).map splitHandoff := by
  rw [measure_withoutHeavy,handoff,PMF.map_comp]
  rfl

theorem physical_handoff (s : SourceStopExecution.Recorder.Memory d) :
    (handoff (T := T) (withoutHeavy R) s).map splitHandoff =
      (V19SourceCapture.measure R s).map (fun p => (blank (sites := sites) (rawLog p),p.terminal.map Prod.snd)) := by
  simp only [handoff,PMF.map_comp,measure_withoutHeavy,Function.comp_def,splitHandoff,blank,rawLog]
  congr 1
  funext p
  rw [show firstCandidate (withoutHeavy R) p.records = (fun _ => none) from funext (empty_candidates R p.records)]


section Native
open TwoPhaseCommitment RecorderInstrument V19PublicKey
variable {F : NativeTargetHash.Family} {C : Circuit} {W : ℕ} [NeZero W]
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (clock : V19OrderedRecorder.SourceClock A n) (active : Active A n)
  (ops : Fin (A.copies.count n) → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices fingerprints Image)

private abbrev physicalOps := fun i t c => withoutHeavy (ops i t c)

private def report (i : Fin (A.copies.count n))
    (mem : V19OrderedRecorder.Memory F A n W (Saved T padded estimates seeds indices fingerprints sites))
    (p : Capture T padded C.memory estimates seeds indices fingerprints) :
    Option (Message × (V19OrderedRecorder.Memory F A n W (Saved T padded estimates seeds indices fingerprints sites) × State C.memory)) :=
  p.terminal.map fun terminal =>
    ([],{mem with sources := Function.update mem.sources i (blank (rawLog p))},terminal.2)

omit [NeZero W] in
/-- The native action can use the raw instrument directly. Its label and state
produce every live report with the correct weight, and every failed stop aborts. -/
theorem capture_raw (i : Fin (A.copies.count n)) (enabled : active i = true)
    (t : Transcript) (c : C.Control)
    (mem : V19OrderedRecorder.Memory F A n W (Saved T padded estimates seeds indices fingerprints sites))
    (ρ : State C.memory) :
    (V19SourceAbort.capture A n clock active (physicalOps A n ops) (clock.tick i) t c mem).run ρ =
      (V19RecorderInstrument.measured (instrument (T := T) (ops i t c) true) ρ).map
        (fun out => report A n i mem (readCapture out)) := by
  let R := ops i t c
  rw [V19SourceAbort.capture_at A n clock active (physicalOps A n ops) i enabled]
  change ((handoff (withoutHeavy R) ⟨true,ρ⟩).map _) = _
  rw [handoff, measure_withoutHeavy, PMF.map_comp]
  have rawLaw := measured_eq_capture (T := T) R ⟨true,ρ⟩
  rw [← rawLaw,PMF.map_comp]
  congr 1
  funext z
  let p := readCapture z
  change V19SourceAbort.handoffReport A n i mem (p, firstCandidate (withoutHeavy R) p.records) = report A n i mem p
  rw [show firstCandidate (withoutHeavy R) p.records = (fun _ => none) from funext (empty_candidates R _)]
  unfold V19SourceAbort.handoffReport splitHandoff report blank rawLog
  cases term : p.terminal <;> rfl

end Native

section Bound
open TwoPhaseCommitment RecorderInstrument V19PublicKey V19InstrumentReflection
variable {len : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily len) (C : Circuit) (n : ℕ)
private abbrev S := V19Grid.schedule I.wire f
variable (normal : (S I f).normal n = true) {W : ℕ} [NeZero W]
  {Ω E Lbl : Type} [Fintype Ω] [Fintype E] [Fintype Lbl]
  (ops : Fin ((S I f).copies.count n) → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (init : Fin ((S I f).copies.count n) → Raw T padded estimates seeds indices fingerprints)
  (root : Fin ((S I f).copies.count n) → Transcript → Message → C.Control →
    Raw T padded estimates seeds indices fingerprints → Plan Ω E Lbl C.memory)
  (decode : Lbl → Option (Bits (F.width n))) (negate : Bool)
  (L : Implementation C) (positive : 1 ≤ n) (dummy : Bits (F.width n))

private abbrev rawRoot := fun i t m c (s : Saved T padded estimates seeds indices fingerprints sites) => root i t m c (erase s)
private abbrev rawInit := fun i => blank (sites := sites) (init i)

abbrev experiment := V19GuardedTransfer.experiment I f C n normal (physicalOps (S I f) n ops)
  (rawInit I f n init (sites := sites)) (rawRoot I f C n root (sites := sites)) decode negate L positive dummy (W := W)

abbrev forcedSuccess := V19GuardedTransfer.forcedSuccess I f C n normal (physicalOps (S I f) n ops)
  (rawInit I f n init (sites := sites)) (rawRoot I f C n root (sites := sites)) decode negate L positive (W := W)

abbrev guessingAverage := V19GuardedTransfer.guessingAverage I f C n normal (physicalOps (S I f) n ops)
  (rawInit I f n init (sites := sites)) (rawRoot I f C n root (sites := sites)) decode negate (W := W)

/-- Replacing every heavy set, including adaptively at each public history,
preserves the entire two-stage target experiment. -/
theorem experiment_invariant
    (h : Fin ((S I f).copies.count n) → Transcript → C.Control → Fin sites → Fin indices → Finset Image) :
    experiment I f C n normal (fun i t c => {ops i t c with heavy := h i t c}) init root decode negate L positive dummy (W := W) =
      experiment I f C n normal ops init root decode negate L positive dummy (W := W) := rfl

/-- The operational bound with the physical root receiving only raw records.
The proof-only heavy sets play no role in either native stage. -/
theorem physical_bound :
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^((S I f).repetitionsPred n+1)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (experiment I f C n normal ops init root decode negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n (forcedSuccess I f C n normal ops init root decode negate L positive (W := W)) / 2) / 2 +
      2 * guessingAverage I f C n normal ops init root decode negate (W := W) :=
  V19GuardedTransfer.physical_bound I f C n normal _ _ _ decode negate L positive dummy

end Bound

end
end OwfCommit.V19RawSource
