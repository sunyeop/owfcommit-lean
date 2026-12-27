import OwfCommit.Protocol.PublicTheorem
import OwfCommit.Binding.SecondPhase.SecondIdentification

/-! Statistical hiding for the actual stopped protocol. The transcript bound
uses the realized first phase and original-mass second continuation. -/
namespace OwfCommit.PublicHiding

open Filter ClassicalInteraction TreeArgument
open scoped ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

/-- The second continuation evidence at a fixed selected threshold. -/
abbrev ReplayAt (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
    (h : ThresholdParameters.output n 0 < n) (A : TreeThresholds (f n) (ThresholdParameters.depth n)) :=
  ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
    Nonempty (CompletedRows.Replay K f h A Q)

/-- The statistical error from one good grid component in each repetition. -/
def error (F : NativeTargetHash.Family) (n : ℕ) : ℝ≥0∞ :=
  (SequentialSoundness.logSquaredRounds n : ℝ≥0∞) * copyError F n

theorem error_negligible (F : NativeTargetHash.Family) : Negligible (error F) := by
  have wide : ∀ᶠ n in atTop, n ≤ F.targetHashGame.width n :=
    Eventually.of_forall F.width_ge
  have gap : ∀ᶠ n in atTop, n ≤ F.width n - F.outputWidth n :=
    Eventually.of_forall F.gap
  have logPos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have tree : Negligible (fun n => treeHidingError (F.targetHashGame.width n)) :=
    negligible_of_eventually_le_exp_sum (by norm_num) (by positivity) wide wide
      (Eventually.of_forall fun _ => le_rfl)
  have mask : Negligible (fun n => maskHidingError (F.width n - F.outputWidth n)) :=
    negligible_of_eventually_le_exp (by positivity) gap (Eventually.of_forall fun _ => le_rfl)
  exact hiding_negligible_of_repetition tree mask
    (Eventually.of_forall SequentialSoundness.logSquaredRounds_le)
    (Eventually.of_forall fun _ => le_rfl)

/-- The actual scheduled transcripts, with the public abort rule applied.
One selected threshold with second replay suffices at this length. -/
theorem transcriptBound_of_replay (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
    (h : ThresholdParameters.output n 0 < n) (A : TreeThresholds (f n) (ThresholdParameters.depth n))
    (replay : ReplayAt K f h A) :
    ClassicalTranscriptBound (PublicTheorem.protocol K f) n (error F n) := by
  let T := ProtocolGrid.schedule K f
  let selected := ScheduledSecurity.selectedIndex K f h A
  have phases : StoppedSecurity.Phases K f n h A := ⟨replay⟩
  have copies (j : Fin (T.repetitionsPred n + 1)) :
      ClassicalTranscriptBound
        (SharedHiding.copyProtocol T.copies n ((T.copies.pair n).symm (selected,j)))
        n (copyError F n) :=
    copyBound_of_phases n selected j (ProtocolGrid.inputWidth K f n (by omega))
      (ProtocolGrid.outputWidth K f n) (ProtocolGrid.maskUniversal K f n) (phases.bounds j)
  have normal : T.copies.normal n = true := decide_eq_true h
  have repeats : T.copies.repetitionsPred n + 1 = SequentialSoundness.logSquaredRounds n :=
    ProtocolGrid.repetitionCount K f n
  apply (ExchangeGrammar.rule K f).transcriptBound
  have bound := SharedHiding.transcriptBound T.copies n normal selected copies
  simpa only [error, repeats] using bound

/-- The public transcript bound at all normal lengths of the schedule. -/
theorem transcriptBound (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
    (h : ThresholdParameters.output n 0 < n) :
    ClassicalTranscriptBound (PublicTheorem.protocol K f) n (error F n) := by
  obtain ⟨A⟩ := treeThresholds_exist (by omega : 0 < n) (f n) (ThresholdParameters.depth n)
  exact transcriptBound_of_replay K f h A (fun Q => ⟨SecondIdentification.replay K f h A Q⟩)

/-- The operational quantum view includes the receiver's reference. -/
theorem quantumView_le (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) {n : ℕ}
    (h : ThresholdParameters.output n 0 < n) (R : QuantumReceiver) :
    (views (PublicTheorem.protocol K f) n R).traceDistance ≤ error F n :=
  quantumView_le_of_classical _ _ (transcriptBound K f h) R

/-- It suffices that one grid threshold have second replay at each
sufficiently large security parameter. -/
theorem statisticallyHiding_of_selected (B : SenderSemantics) (K : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d)
    (replay : ∀ᶠ n in atTop, ∃ (h : ThresholdParameters.output n 0 < n)
      (A : TreeThresholds (f n) (ThresholdParameters.depth n)), ReplayAt K f h A) :
    StatisticallyHiding B.execution (PublicTheorem.protocol K f) := by
  apply statisticallyHiding_of_classical_transcripts B (error_negligible F)
  filter_upwards [replay] with n existsReplay
  obtain ⟨h,A,replay⟩ := existsReplay
  exact transcriptBound_of_replay K f h A replay

/-- Choose the grid threshold by the finite overlap theorem. -/
theorem statisticallyHiding_of_replay (B : SenderSemantics)
    (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
    (replay : ∀ᶠ n in atTop, ∀ (h : ThresholdParameters.output n 0 < n)
      (A : TreeThresholds (f n) (ThresholdParameters.depth n)), ReplayAt K f h A) :
    StatisticallyHiding B.execution (PublicTheorem.protocol K f) := by
  apply statisticallyHiding_of_selected B K f
  filter_upwards [ThresholdParameters.eventual_normal,replay] with n h second
  obtain ⟨A⟩ := treeThresholds_exist (by omega : 0 < n) (f n) (ThresholdParameters.depth n)
  exact ⟨h,A,second h A⟩

/-- The scheduled public-abort protocol is statistically hiding. -/
theorem statisticallyHiding (B : SenderSemantics) (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) :
    StatisticallyHiding B.execution (PublicTheorem.protocol K f) :=
  statisticallyHiding_of_classical_transcripts B (error_negligible F)
    (ThresholdParameters.eventual_normal.mono fun _ h => transcriptBound K f h)

end
end OwfCommit.PublicHiding
