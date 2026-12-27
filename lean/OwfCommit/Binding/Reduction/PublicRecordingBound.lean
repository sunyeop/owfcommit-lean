import OwfCommit.Recording.Roots.LookaheadWitness
import OwfCommit.Recording.Roots.RootRepairBound

/-! The public recording bound with the actual guarded source loss and the
positive-prefix repair rates of the physical stopped root. -/
namespace OwfCommit.PublicRecordingBound

open NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey NativeCoverage
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Word := Bits (F.width n)
variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]
private abbrev Raw := RawSource.Raw T padded estimates seeds indices fingerprints
private abbrev Source := SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
private abbrev Mask := PostMaskCut.Masked C (OrderedRecorder.Memory F (A I f) n W
  (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints)))

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)
  (negate : Bool)
  (candidate : Fin (J I f n) → Fin (s I f n) → Mask I f C n (W := W) (T := T) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints)
    (sites := sites) → Finset (Word (F := F) n))

private abbrev idx (c : Fin (J I f n)) (j : Fin (s I f n)) :=
  MarkedDecomposition.componentCopies (A I f) n c j
private abbrev localBounds := ∀ c j m, some m ∈
    (RootCoverage.preRootLaw I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
      (rawBase I f C n base (sites := sites)) c (idx I f n c j) (W := W)).support →
  RootRepairBound.LocalBounds I f C n normal (rawBase I f C n base) c (idx I f n c j) negate m (candidate c j m)

variable (bounds : localBounds I f C n normal ops init base negate candidate)

/-- All three contributions use the actual guarded process. In particular
the outside probability also appears in the coverage charge. -/
def lossBound (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  let P := rawBase I f C n base (sites := sites)
  let op := physicalOps I f C n ops
  let init' := rawInit I f n init (sites := sites)
  GuardedTransfer.sourceGuessingLoss I f C n normal op init' P some negate (W := W) c j +
    (RootRepairBound.repairMeanOnSupport I f C n normal op init' P c (idx I f n c j) negate (candidate c j) (bounds c j) +
      W * NativeCoverage.outsideMean I f C n normal op init' P c (idx I f n c j) (candidate c j))

private theorem loss_le : RawSource.guessingAverage I f C n normal ops init base some negate (W := W) ≤
    OrderedPublic.forcedAverage I f n (lossBound I f C n normal ops init base negate candidate bounds) := by
  unfold RawSource.guessingAverage GuardedTransfer.guessingAverage OrderedPublic.forcedAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro c _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply add_le_add_right
  exact RootRepairBound.component_bound_onSupport I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
    (rawBase I f C n base) c negate j (candidate c j) (bounds c j)

/-- Ordinary opening gap, charged to the concrete target experiment,
candidate count, outside probability and local source and repair losses. -/
theorem public_bound (L : InstrumentReflection.Implementation C)
    (positive : 1 ≤ n) (dummy : Word (F := F) n)
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W)) :
    OrderedPublic.ordinaryGap I f C n normal negate ≤ (1/2 : ℝ)^(s I f n)/2 +
      Real.sqrt ((OrderedPublic.repetitionCount I f n : ℝ) * W *
        (RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal +
        OrderedPublic.forcedAverage I f n (planCharge I f C n normal ops init base candidate)/2)/2 +
      2 * OrderedPublic.forcedAverage I f n (lossBound I f C n normal ops init base negate candidate bounds) := by
  refine (physical_bound_of_supported_law I f C n normal ops L negate positive init base candidate dummy uses).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (loss_le I f C n normal ops init base negate candidate bounds)
    (by norm_num)) _

/-- A large gap for the original sender yields a collision in the actual
two-stage target experiment once the source and root estimates fit their budgets. -/
theorem large_gap_forces_collision (L : InstrumentReflection.Implementation C)
    (positive : 1 ≤ n) (dummy : Word (F := F) n)
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1)
    (large : let protocol := (ExchangeGrammar.rule I.wire f).protocol (A I f).copies.protocol
      (OrderedPublic.publicCount I f n : ℝ) * δ ≤
        orient negate ((test C protocol n ((ExchangeGrammar.rule I.wire f).valid n)).signedGap protocol n))
    (miss : OrderedPublic.forcedAverage I f n (planCharge I f C n normal ops init base candidate)/2 ≤ δ^2/8)
    (loss : OrderedPublic.forcedAverage I f n (lossBound I f C n normal ops init base negate candidate bounds) ≤ δ^2/8)
    (tail : (1/2 : ℝ)^(s I f n)/2 ≤ δ/8) :
    δ^2/2 < (OrderedPublic.repetitionCount I f n : ℝ) * W *
      (RawSource.experiment I f C n normal ops init base some negate L positive dummy (W := W) true).toReal := by
  have count : 0 < (OrderedPublic.publicCount I f n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_succ _).trans_le (PendingSelection.le_padded (J I f n))
  dsimp only at large
  rw [← OrderedPublic.whole_gap I f C n normal negate] at large
  have lower : δ ≤ OrderedPublic.ordinaryGap I f C n normal negate := (mul_le_mul_iff_right₀ count).mp large
  apply lt_of_not_ge
  intro collision
  have upper := public_bound I f C n normal ops init base negate candidate bounds L positive dummy uses
  have strict := compiler_below_gap pos small collision miss loss tail
  rw [one_div_mul_eq_div] at strict
  exact (lower.trans upper).not_gt strict

section Witness

variable (L : InstrumentReflection.Implementation C) (positive : 1 ≤ n)
private abbrev concrete (c : Fin (J I f n)) :=
  GuardedTransfer.recorder I f C n normal (physicalOps I f C n ops) (rawInit I f n init (sites := sites))
    (rawBase I f C n base) some (W := W) c

/-- The chance of seeing an actual verified witness whose first string is
outside the candidate set, with the original weights of all source and mask aborts. -/
def witnessOutside (c : Fin (J I f n)) (j : Fin (s I f n)) : ℝ :=
  let k := idx I f n c j
  let P := rawBase I f C n base (sites := sites)
  let op := physicalOps I f C n ops
  let init' := rawInit I f n init (sites := sites)
  let D := concrete I f C n normal ops init base (W := W) c
  MarkedMass.mean (RootCoverage.preRootLaw I f C n normal op init' P c k (W := W))
    (RootCoverage.preRootIndex I f C n normal op init' P c k) fun
      | none => 0
      | some z => (((LookaheadWitness.experiment I f D (ExchangeGrammar.rule I.wire f) n k normal L negate positive W
          (P k z.transcript z.packet z.control (z.memory.sources k)) z.transcript z.packet z.control z.memory z.state).map
          (fun report => decide (∃ q, report.2 = some q ∧ q.word ∉ candidate c j z))) true).toReal

theorem witnessOutside_eq
    (uses : NativeOnStops I f C n normal ops L negate positive init base (W := W)) (c : Fin (J I f n)) (j : Fin (s I f n)) :
    witnessOutside I f C n normal ops init base negate candidate L positive c j =
      NativeCoverage.outsideMean I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
        (rawBase I f C n base) c (idx I f n c j) (candidate c j) := by
  let k := idx I f n c j
  let op := physicalOps I f C n ops
  let init' := rawInit I f n init (sites := sites)
  let P := rawBase I f C n base (sites := sites)
  let D := concrete I f C n normal ops init base (W := W) c
  let e := RootCoverage.preRootIndex I f C n normal op init' P c k (W := W)
  have idle := SourceAbort.emit_at_digest (F := F) (W := W) (A I f) n
    (OrderedRecorder.SourceClock.native I.wire f n normal)
    (PrivateStopping.componentActive (A I f) n c) op init' P some k
  unfold witnessOutside NativeCoverage.outsideMean MarkedMass.mean
  refine Finset.sum_congr rfl fun h _ => ?_
  apply congrArg (_ * ·)
  have reached := (e h).property
  generalize atMask : ((RootCoverage.preRootIndex I f C n normal (physicalOps I f C n ops) (rawInit I f n init)
    (rawBase I f C n base) c (idx I f n c j) (W := W)) h).val = m
  cases m with
  | none => rfl
  | some z =>
    change (e h).val = some z at atMask
    rw [atMask] at reached
    exact LookaheadWitness.outside_eq I f D (ExchangeGrammar.rule I.wire f) n k normal L negate positive W
      (P k z.transcript z.packet z.control (z.memory.sources k)) z.transcript z.packet z.control z.memory z.state
      idle (uses c j z reached) (candidate c j z)

end Witness

end
end OwfCommit.PublicRecordingBound
