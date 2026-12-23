import V19RootCoverage
import V19RawSource

/-! Count first occurrences on the native root experiment, weighted by the
actual pre-root law. The candidate set belongs only to the analysis. -/
namespace OwfCommit.V19NativeCoverage

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PrivateStopping V19PublicKey
open RecordingCoverage RecorderFirstOccurrence SourceRootReadout V19RootCoverage
open scoped Classical ENNReal ComplexOrder
noncomputable section

section Count
variable {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y] {d : ℕ}
  (P : Plan Ω E Y d) (W : ℕ) [NeZero W] (s : State d)

private abbrev weight (z : Σ _ : Ω, History E Y W) :=
  ((P.virtual W).branch z (unitReference s.density)).trace.re

def outside (S : Finset Y) : ℝ :=
  uniformStopMass (weight P W s) (fun z j => Outside S (historyTrial W z.2) j)

theorem virtual_le (S : Finset Y) :
    uniformStopMass (weight P W s) (fun z j => Fresh (historyTrial W z.2) j) ≤
      (S.card : ℝ)/W + outside P W s S := by
  have total : ∑ z, weight P W s z = 1 := by
    unfold weight
    rw [← Complex.re_sum,(P.virtual W).sum_branch_trace]
    have h : (unitReference s.density).trace = s.density.trace := by
      simp [unitReference,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
    rw [h,s.normalized,Complex.one_re]
  apply uniform_stop_fresh_le (weight P W s) (fun _ => S) (fun z => historyTrial W z.2)
    (Nat.pos_of_ne_zero (NeZero.ne W))
  · intro z
    exact (Complex.nonneg_iff.mp (((P.virtual W).branch_pos z (s.positive.submatrix _)).trace_nonneg)).1
  · rw [← Finset.sum_mul,total,one_mul]
  · exact le_rfl
end Count

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)

private abbrev A := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Source := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
private abbrev Word := Bits (F.width n)

variable (ops : Fin ((A I f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((A I f).copies.count n) → Source (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
  (root : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
    Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)
  (c : Fin (J I f n))

private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Mask := V19PostMaskCut.Masked C (V19OrderedRecorder.Memory F (A I f) n W
  (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints)))

variable (i : Copy I f n) (candidate : (Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints)) → Finset (Word (F := F) n))

/-- Both terms use the actual mask law. A pre-root abort contributes zero. -/
def candidateMean : ℝ :=
  V19MarkedMass.mean (preRootLaw I f C n normal ops initial root c i (W := W))
    (preRootIndex I f C n normal ops initial root c i) (fun m => m.elim 0 fun z => ((candidate z).card : ℝ))

def outsideMean : ℝ :=
  V19MarkedMass.mean (preRootLaw I f C n normal ops initial root c i (W := W))
    (preRootIndex I f C n normal ops initial root c i) (fun m => m.elim 0 fun z =>
      outside (root i z.transcript z.packet z.control (z.memory.sources i)) W z.state (candidate z))

theorem virtualAverage_le :
    virtualAverage I f C n normal ops initial root c i (W := W) ≤
      candidateMean I f C n normal ops initial root c i candidate / W +
      outsideMean I f C n normal ops initial root c i candidate := by
  have point (m : Option (Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))) : virtualAt I f C n root i m ≤
      (m.elim 0 (fun z => ((candidate z).card : ℝ))) / W +
      m.elim 0 (fun z => outside (root i z.transcript z.packet z.control (z.memory.sources i)) W z.state (candidate z)) := by
    cases m with
    | none => simp [virtualAt]
    | some m => exact virtual_le _ W m.state (candidate m)
  unfold virtualAverage candidateMean outsideMean V19MarkedMass.mean
  simp only [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [div_eq_mul_inv,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  simpa only [div_eq_mul_inv] using point _

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- On a selected copy the native forced branch pays only for candidates and for
accepted trials outside them. Both means use the state after the emitted mask. -/
theorem forced_le (j : Fin (s I f n)) :
    let concrete := withNativeTrial I f C n normal root L negate positive
    let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.forcedSuccess I f C n normal ops initial concrete some negate L positive (W := W) c j ≤
      candidateMean I f C n normal ops initial concrete c copy candidate / W +
      outsideMean I f C n normal ops initial concrete c copy candidate := by
  dsimp only
  exact (forcedSuccess_le I f C n normal ops initial root c L negate positive j).trans
    (virtualAverage_le I f C n normal ops initial _ c _ candidate)

section Raw

open V19RawSource
variable (init : Copy I f n → Raw T padded estimates seeds indices fingerprints)
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw T padded estimates seeds indices fingerprints → Plan Ω E (Word (F := F) n) C.memory)

abbrev physicalOps := fun i t c => withoutHeavy (ops i t c)
abbrev rawInit := fun i => blank (sites := sites) (init i)
abbrev rawBase := fun i t m c (z : Source (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints) (sites := sites)) => base i t m c (erase z)

/-- The operational root receives only the source's raw records. The native
reader draws a new receiver key and all remaining receiver coins on each call. -/
def nativeRoot (i : Copy I f n) (t : Transcript) (m : Message) (c : C.Control)
    (z : Raw T padded estimates seeds indices fingerprints) : Plan Ω E (Word (F := F) n) C.memory :=
  { base i t m c z with trial := fun _ =>
      V19PrivateRootTrial.instrument I f C (rule I f) n i normal L negate positive t m c }

variable (candidates : Fin (J I f n) → Fin (s I f n) →
  Mask I f C n (W := W) (T := T) (padded := padded) (estimates := estimates)
    (seeds := seeds) (indices := indices) (fingerprints := fingerprints) (sites := sites) → Finset (Word (F := F) n))

/-- The two counting terms on the root plan actually run, including its own
reverse and repair channels on every completed cycle. -/
def planCharge (component : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  let raw := rawBase I f C n base (sites := sites)
  let copy := V19MarkedDecomposition.componentCopies (A I f) n component j
  candidateMean I f C n normal (physicalOps I f C n ops) (rawInit I f n init) raw component copy (candidates component j) / W +
    outsideMean I f C n normal (physicalOps I f C n ops) (rawInit I f n init) raw component copy (candidates component j)

private theorem bound_with_charge (dummy : Word (F := F) n)
    (bound : ∀ component j, V19RawSource.forcedSuccess I f C n normal ops init base some negate L positive (W := W) component j ≤
      planCharge I f C n normal ops init base candidates component j) :
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (V19RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n (planCharge I f C n normal ops init base candidates) / 2) / 2 +
      2 * V19RawSource.guessingAverage I f C n normal ops init base some negate (W := W) := by
  refine (V19RawSource.physical_bound I f C n normal ops init base some negate L positive dummy (W := W)).trans ?_
  apply add_le_add_left
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold V19OrderedPublic.forcedAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun j _ => bound c j))

/-- The expected candidate count and the accepted trials outside the
candidate set are charged on exactly the same mask distribution. -/
def charge (component : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  planCharge I f C n normal ops init (nativeRoot I f C n normal L negate positive base) candidates component j

theorem physical_bound (dummy : Word (F := F) n) :
    let native := nativeRoot I f C n normal L negate positive base
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (V19RawSource.experiment I f C n normal ops init native some negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n
          (charge I f C n normal ops L negate positive init base candidates) / 2) / 2 +
      2 * V19RawSource.guessingAverage I f C n normal ops init native some negate (W := W) := by
  dsimp only
  apply bound_with_charge
  intro component j
  exact forced_le I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
    (rawBase I f C n base) component (candidates component j) L negate positive j
/-- Equality of the extra word read is needed only on reached stopped posteriors. -/
def NativeOnStops : Prop :=
  ∀ (component : Fin (J I f n)) (j : Fin (s I f n)),
      let copy := V19MarkedDecomposition.componentCopies (A I f) n component j
      let raw := rawBase I f C n base (sites := sites)
      ∀ m, some m ∈ (preRootLaw I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
          raw component copy (W := W)).support →
        ∀ z ∈ (stoppedRoot I f C n raw copy m).support,
          SourceStopExecution.Quantum.law ((raw copy m.transcript m.packet m.control (m.memory.sources copy)).trial z.1.1) z.2 =
            SourceStopExecution.Quantum.law (V19PrivateRootTrial.instrument I f C (rule I f) n copy normal
              L negate positive m.transcript m.packet m.control) z.2

/-- Use the recorder's own quantum states and previous repairs throughout.
Only the classical result of the extra read on a reached stopped state
needs to agree with the freshly sampled native word. -/
theorem physical_bound_of_supported_law (dummy : Word (F := F) n)
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W)) :
    V19OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((V19OrderedPublic.repetitionCount I f n : ℝ) * W *
        (V19RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        V19OrderedPublic.forcedAverage I f n (planCharge I f C n normal ops init base candidates) / 2) / 2 +
      2 * V19RawSource.guessingAverage I f C n normal ops init base some negate (W := W) := by
  apply bound_with_charge
  intro component j
  exact (forcedSuccess_le_of_supported_law I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
    (rawBase I f C n base) component L negate positive j (uses component j)).trans
    (virtualAverage_le I f C n normal _ _ _ component _ (candidates component j))

end Raw

end
end OwfCommit.V19NativeCoverage
