import OwfCommit.Binding.NativeCoverage
import OwfCommit.Binding.GuessEffect

/-! Evaluate the signed recording loss on the actual input to each stopped root. -/
namespace OwfCommit.LocalRootLoss

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument PrivateStopping PublicHashKey
open CompilerTarget RootCoverage
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev rule := ExchangeGrammar.rule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev clock := OrderedRecorder.SourceClock.native I.wire f n normal

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Source := SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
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
private abbrev Mask := PostMaskCut.Masked C (OrderedRecorder.Memory F (A I f) n W
  (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints)))

private abbrev active := PrivateStopping.componentActive (A I f) n c
private abbrev D := GuardedTransfer.recorder I f C n normal ops initial root some (W := W) c
private abbrev choose : PrivateStopping.Predicate (D I f C n normal ops initial root c (W := W)) (A I f) n :=
  fun idx t y mem => PreKeyRecorder.choose I f n idx t y mem.lists
local notation "D₀" => (D I f C n normal ops initial root c (W := W))
local notation "M₀" => (Mask I f C n (W := W) (T := T) (padded := padded) (estimates := estimates)
  (seeds := seeds) (indices := indices) (fingerprints := fingerprints) (sites := sites))
variable (i : Copy I f n)
private abbrev pack (m : M₀) : OrderedArrival.Saved D₀ :=
  ⟨m.transcript,⟨m.packet,m.control,m.state,m.memory⟩⟩

private def operation (recordRoot : Bool) (m : Option M₀) : PMF (Option (OrderedArrival.Saved D₀)) :=
  if recordRoot then captureRoot I f C n normal ops initial root c i m else PMF.pure (m.map (pack I f C n normal ops initial root c))

private theorem mask_step (onCopy : active I f n c i = true) (r : Bool) (p : Option (Row D₀)) :
    GuessEffect.maskStep D₀ (A I f) n i r p =
      (sendAtMask I f C n normal ops initial root c i p).bind
        (operation I f C n normal ops initial root c i r (W := W)) := by
  cases r with
  | true => exact emission_eq_preRoot I f C n normal ops initial root c i onCopy p
  | false =>
    cases p with
    | none => simp [GuessEffect.maskStep,sendAtMask,operation]
    | some p =>
      simp only [GuessEffect.maskStep,Bool.false_eq_true,ite_false,emitBefore]
      rw [SourceAbort.capture_idle (F := F) (W := W) (A I f) n (clock I f n normal) (active I f n c)
        ops initial root some _ (SourceAbort.native_source_off_at_mask I.wire f n normal (active I f n c) i) p,
        PMF.pure_bind]
      simp only [sendAtMask,PostMaskCut.sendMask,← PMF.bind_pure_comp,PMF.bind_bind,Function.comp_apply,PMF.pure_bind]
      apply congrArg (PMF.bind _)
      funext o
      rcases o with _ | ⟨m,c,s⟩ <;> rfl

theorem prior_eq (onCopy : active I f n c i = true) (r : Bool) :
    GuessEffect.maskPrior I f D₀ n (rule I f) normal i (choose I f C n normal ops initial root c)
      (active I f n c) r =
      (preRootLaw I f C n normal ops initial root c i).bind (operation I f C n normal ops initial root c i r (W := W)) := by
  unfold GuessEffect.maskPrior GuessEffect.maskLaw preRootLaw
  rw [PMF.bind_bind]
  congr 1
  funext past
  rw [UnreadCoins.pending I.wire f D₀ (rule I f) n i normal (choose I f C n normal ops initial root c)
    (active I f n c) false true past _ (UnreadCoins.blankFuture (A I f) n i (UnreadCoins.firstWidth I.wire f n normal i)),
    PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext (mask_step I f C n normal ops initial root c i onCopy r))

private theorem mean_bind {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support) (test : X → PMF Bool) :
    CompilerTarget.probability (μ.bind test) =
      MarkedMass.mean μ e (fun x => CompilerTarget.probability (test x)) := by
  unfold CompilerTarget.probability MarkedMass.mean
  rw [ProverResponseLaw.Sectors.bind_support μ e,ENNReal.toReal_sum]
  · simp only [ProverResponseLaw.prefixWeight,ENNReal.toReal_mul]
  · intro j _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

variable (negate : Bool)
private abbrev score := GuessEffect.fairOnMask I f D₀ n (rule I f) negate normal c i

/-- At a live mask, compare the same fair continuation before and after the
actual stopped root operation. A missing mask has zero local loss. -/
def localLoss (m : Option M₀) : ℝ :=
  match m with
  | none => 0
  | some z => OpeningHybrid.born (GuessEffect.binaryEffect I f n (rule I f) negate normal c i
      z.transcript z.packet z.control) z.state.density -
      CompilerTarget.probability ((captureRoot I f C n normal ops initial root c i (some z)).bind
        (score I f C n normal ops initial root c i negate))

theorem component_eq (j : Fin (s I f n)) :
    let copy := MarkedDecomposition.componentCopies (A I f) n c j
    GuardedTransfer.rootGuessingLoss I f C n normal ops initial root some negate (W := W) c j =
      MarkedMass.mean (preRootLaw I f C n normal ops initial root c copy (W := W))
        (preRootIndex I f C n normal ops initial root c copy)
        (localLoss I f C n normal ops initial root c copy negate) := by
  let k := MarkedDecomposition.componentCopies (A I f) n c j
  have onCopy : active I f n c k = true := PendingSelection.copy_active I f n c j
  dsimp only
  refine (GuessEffect.componentRootLoss I f D₀ n negate normal c (choose I f C n normal ops initial root c) j).trans ?_
  change CompilerTarget.probability ((GuessEffect.maskPrior I f D₀ n (rule I f) normal k
    (choose I f C n normal ops initial root c) _ false).bind _) - _ = _
  rw [prior_eq I f C n normal ops initial root c k onCopy false,prior_eq I f C n normal ops initial root c k onCopy true,
    PMF.bind_bind,PMF.bind_bind,mean_bind _ (preRootIndex I f C n normal ops initial root c k),
    mean_bind _ (preRootIndex I f C n normal ops initial root c k)]
  unfold MarkedMass.mean
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [← mul_sub]
  congr 1
  cases row : ((preRootIndex I f C n normal ops initial root c k (W := W)) h).val with
  | none => simp [operation,captureRoot,localLoss]
  | some z =>
    simp only [operation,Bool.false_eq_true,ite_false,ite_true,Option.map_some,PMF.pure_bind]
    change CompilerTarget.probability (GuessEffect.fairGuess I f n (rule I f) negate normal c k
      z.transcript z.packet z.control z.state) - _ = _
    rw [GuessEffect.binaryEffect_atom]
    rfl

/-- Each stopped outcome contributes its unnormalized Kraus branch. In
particular the final estimate is included even when its previous list is empty. -/
theorem stopped_score (z : M₀) :
    let effect := GuessEffect.binaryEffect I f n (rule I f) negate normal c i z.transcript z.packet z.control
    let inst := (root i z.transcript z.packet z.control (z.memory.sources i)).liveStopped W
    localLoss I f C n normal ops initial root c i negate (some z) = OpeningHybrid.born effect z.state.density -
      ∑ y, OpeningHybrid.born effect (SourceRootReadout.branchOperator inst y z.state.density) := by
  dsimp only
  simp only [localLoss,sub_right_inj]
  simp only [captureRoot,OrderedRecorder.rootOperation,PostMaskCut.instrumentOperation,
    PreKeyInstrument.measured,PMF.bind_map,PMF.map_comp]
  let inst := (root i z.transcript z.packet z.control (z.memory.sources i)).liveStopped W
  let guess := GuessEffect.fairGuess I f n (rule I f) negate normal c i z.transcript z.packet z.control
  let effect := GuessEffect.binaryEffect I f n (rule I f) negate normal c i z.transcript z.packet z.control
  change (((SourceStopExecution.Quantum.law inst z.state).bind fun y =>
    guess (SourceStopExecution.Quantum.posterior inst z.state y)) true).toReal = _
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_mul]
    change _ * CompilerTarget.probability (guess _) = _
    rw [GuessEffect.binaryEffect_atom,SourceRootReadout.branchOperator,← SourceStopExecution.Quantum.posterior_weight inst z.state y]
    simp [OpeningHybrid.born,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]
  · intro y _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

end
end OwfCommit.LocalRootLoss
