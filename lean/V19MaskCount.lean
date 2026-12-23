import V19MaskCandidates
import V19NativeCoverage
import V19ParentCountingLaw
import V19FiniteMean

/-! Masking the first-root candidates can only reduce the candidate count,
even when the sender chooses the mask from its measured private state. -/
namespace OwfCommit.V19MaskCount

open InteractiveHashing NativeSenderOpening V19PublicKey V19PrivateStopping V19CausalIH
open RecorderInstrument
open scoped Classical ENNReal

open private OwfCommit.V19TreeCandidates.rootMessages OwfCommit.V19TreeCandidates.rootIndices from V19TreeCandidates
open private OwfCommit.V19ParentCountingLaw.guarded OwfCommit.V19ParentCountingLaw.choose from V19ParentCountingLaw

noncomputable section

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
  (normal : (V19Grid.schedule K f).normal n = true)

private abbrev A := V19Grid.schedule K f

variable (i : Fin ((A K f).copies.count n))

/-- The number of first-root messages determined by the current transcript and
the protected source lists, before checking the width or applying a mask. -/
def rootCount (wire : Transcript) (saved : ℕ → Finset Message) : ℕ :=
  (OwfCommit.V19TreeCandidates.rootMessages K f n normal i wire saved).card

/-- A malformed packet gives the empty set; a well-formed packet acts on a
subset of the first-root messages represented at the native target width. -/
theorem card_le_rootCount (positive : 1 ≤ n) (wire : Transcript) (packet : Message)
    (saved : ℕ → Finset Message) :
    (V19TreeCandidates.masked K f n normal i positive wire packet saved).card ≤
      rootCount K f n normal i wire saved := by
  have indices :
      (OwfCommit.V19TreeCandidates.rootIndices K f n normal i wire saved).card ≤ rootCount K f n normal i wire saved := by
    rw [← Finset.card_image_of_injective (OwfCommit.V19TreeCandidates.rootIndices K f n normal i wire saved) List.ofFn_injective]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp ha).2
  unfold V19TreeCandidates.masked
  split
  · exact Nat.zero_le _
  · exact Finset.card_image_le.trans indices

/-- Physical mask emission retains the wire and record that determined the
root count. All aborts score zero. -/
theorem sendMask_le {C : Circuit} {M : Type} (positive : 1 ≤ n)
    (saved : Transcript → M → ℕ → Finset Message) (j : ℕ)
    (t : Transcript) (old : V19SenderPreKey.Private C) (memory : M) :
    expect (V19PostMaskCut.sendMask j t old memory) (fun out => out.elim 0 fun m =>
      ((V19TreeCandidates.masked K f n normal i positive
        (m.transcript.drop (i.val * (A K f).copies.span n)) m.packet
        (saved m.transcript m.memory)).card : ℝ≥0∞)) ≤
      (rootCount K f n normal i (t.drop (i.val * (A K f).copies.span n)) (saved t memory) : ℝ≥0∞) := by
  rw [V19PostMaskCut.sendMask, expect_map]
  apply expect_le_const
  rintro (_ | ⟨packet,c,s⟩)
  · exact zero_le
  · simp only [Option.map_some, Option.elim_some]
    exact_mod_cast card_le_rootCount K f n normal i positive
      (t.drop (i.val * (A K f).copies.span n)) packet (saved t memory)

section Native

variable (I : Index F) (C : Circuit) (native : (A I.wire f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Source := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

variable (ops : Fin ((A I.wire f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((A I.wire f).copies.count n) →
    Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints))
  (root : Fin ((A I.wire f).copies.count n) → Transcript → Message → C.Control →
    Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((A I.wire f).componentsPred n+1))
  (copy : Fin ((A I.wire f).copies.count n))

local notation "D₀" => (OwfCommit.V19ParentCountingLaw.guarded I f C n native ops initial root component (W := W))
local notation "R₀" => (V19Abort.rule I.wire f)
local notation "active₀" => (componentActive (A I.wire f) n component)
local notation "choose₀" => (OwfCommit.V19ParentCountingLaw.choose I f C n native ops initial root component (W := W))
local notation "send₀" => (V19RootCoverage.sendAtMask I f C n native ops initial root component copy (W := W))

variable (slack : ℕ) (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)

private def savedAt (t : Transcript) (m : V19OrderedRecorder.Memory F (A I.wire f) n W
    (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints))) : ℕ → Finset Message :=
  V19MaskCandidates.saved (sites := sites) I.wire f n native copy slack fingerprint t
    (V19RawSource.erase (m.sources copy))

/-- The first-root candidate count on the actual pending row, using the same
saved source log that is retained in the physical mask outcome. -/
def pendingCount (p : Option (Row D₀)) : ℕ :=
  p.elim 0 fun row => rootCount I.wire f n native copy
    (row.transcript.drop (copy.val * (A I.wire f).copies.span n))
    (savedAt f n I native copy slack fingerprint row.transcript row.memory)

theorem sendAtMask_le (positive : 1 ≤ n) (p : Option (Row D₀)) :
    expect (send₀ p) (fun out => out.elim 0 fun m =>
      ((V19MaskCandidates.atMask I.wire f n native copy positive slack fingerprint m).card : ℝ≥0∞)) ≤
      (pendingCount f n I C native ops initial root component copy slack fingerprint p : ℝ≥0∞) := by
  cases p with
  | none => simp [V19RootCoverage.sendAtMask, pendingCount]
  | some p =>
    exact sendMask_le I.wire f n native copy positive
      (savedAt f n I native copy slack fingerprint)
      _ p.transcript (p.control,p.state) p.memory

open V19FreshParent (LeafPast sourceRows tape blankParents sourceCut)
open V19ParentJobCoins (jobs)
open V19ParentCountingLaw (freshJobs)

/-- Completed source and parent jobs, just before the selected mask send. -/
def pendingJobLaw : PMF (Option (Row D₀)) :=
  (PMF.uniformOfFintype (LeafPast I.wire f n native copy)).bind fun leaf =>
    (sourceRows I.wire f D₀ R₀ n native copy choose₀ active₀
      (tape I.wire f n native copy leaf (blankParents I.wire f n native copy))).bind
      (freshJobs D₀ R₀ n (jobs I.wire f n native copy) (sourceCut I.wire f n native copy))

theorem preRootLaw_eq :
    V19RootCoverage.preRootLaw I f C n native ops initial root component copy (W := W) =
      (pendingJobLaw f n I C native ops initial root component copy (W := W)).bind send₀ := by
  rw [V19ParentCountingLaw.guarded_job_law]
  simp only [pendingJobLaw, PMF.bind_bind]

/-- The cardinality contribution to coverage is bounded by the expected
first-root message count on the guarded job law before the actual mask send. -/
theorem candidateMean_le (positive : 1 ≤ n) :
    ENNReal.ofReal (V19NativeCoverage.candidateMean I f C n native ops initial root component copy (W := W)
      (V19MaskCandidates.atMask I.wire f n native copy positive slack fingerprint)) ≤
      expect (pendingJobLaw f n I C native ops initial root component copy (W := W))
        (fun p => (pendingCount f n I C native ops initial root component copy slack fingerprint p : ℝ≥0∞)) := by
  let count (out : Option (V19PostMaskCut.Masked C
      (V19OrderedRecorder.Memory F (A I.wire f) n W
        (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
          (indices := indices) (fingerprints := fingerprints))))) : ℕ :=
    out.elim 0 (fun m => (V19MaskCandidates.atMask I.wire f n native copy positive slack fingerprint m).card)
  have scoreReal : (fun out => (count out : ℝ)) = (fun out => out.elim 0 fun m =>
      ((V19MaskCandidates.atMask I.wire f n native copy positive slack fingerprint m).card : ℝ)) := by
    funext out
    cases out <;> simp only [count, Option.elim_none, Option.elim_some, Nat.cast_zero]
  have scoreENN : (fun out => (count out : ℝ≥0∞)) = (fun out => out.elim 0 fun m =>
      ((V19MaskCandidates.atMask I.wire f n native copy positive slack fingerprint m).card : ℝ≥0∞)) := by
    funext out
    cases out <;> simp only [count, Option.elim_none, Option.elim_some, Nat.cast_zero]
  have score := V19FiniteMean.ofReal_mean_nat
    (V19RootCoverage.preRootLaw I f C n native ops initial root component copy (W := W))
    (V19RootCoverage.preRootIndex I f C n native ops initial root component copy (W := W)) count
  rw [scoreReal, scoreENN] at score
  rw [V19NativeCoverage.candidateMean, score, preRootLaw_eq, expect_bind]
  exact expect_mono _ (sendAtMask_le f n I C native ops initial root component copy slack fingerprint positive)

end Native

end
end OwfCommit.V19MaskCount
