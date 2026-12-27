import OwfCommit.Commitment.PublicStopHiding
import OwfCommit.Commitment.PublicStopBinding
import OwfCommit.Protocol.ScheduledSecurity
import OwfCommit.Recording.Roots.RootReplay
import OwfCommit.Protocol.CompletedRows
import OwfCommit.Binding.SelectedRootRead
import OwfCommit.Binding.SecondPhase.SecondIdentification
import OwfCommit.Binding.CompilerOpeningTests

/-!
Apply the binding reduction to the subnormalized state on valid public histories. The
sender and distinguisher interact with the stopped protocol throughout.
-/
namespace OwfCommit.StoppedSecurity
open TreeArgument PublicStop Filter
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

abbrev padded (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) := protocol (ProtocolGrid.schedule K f)

structure Phases (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (h : ThresholdParameters.output n 0 < n) (A : TreeThresholds (f n) (ThresholdParameters.depth n)) : Prop where
  second : ∀ {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages), Nonempty
    (CompletedRows.Replay K f h A Q)

theorem Phases.bounds {K : ProtocolGrid.KeyWire F} {f : FunctionFamily d} {n h A}
    (E : Phases K f n h A) (j : Fin ((ProtocolGrid.schedule K f).repetitionsPred n+1)) :
    TreePhaseBounds (ProtocolGrid.schedule K f) F n (ScheduledSecurity.selectedIndex K f h A) j := by
  have width : (ProtocolGrid.schedule K f).inputPred n+1 = F.targetHashGame.width n :=
    ProtocolGrid.inputWidth K f n (by omega)
  have same : (ProtocolGrid.schedule K f).tree n (ScheduledSecurity.selectedIndex K f h A) j =
      RootReplay.selectedCode K f h A := ProtocolGrid.repetition_same_code K f n _ j 0
  constructor
  · intro messages Q
    let P := FirstIdentification.schedule K f h A
    have completed := SelectedRootRead.completed K f h A Q
    have H := RootReplay.firstEvidence Q _ A (RootReplay.scheduledWidth K f h) (P.localRun Q)
      (FirstPhaseRows.rows K f h A Q _ completed)
    rw [same]
    simpa only [NativeRootHiding.treeErrorReal_eq,← width,NativePhaseHiding.delta] using H.hides
  · intro messages Q test range
    obtain ⟨rows⟩ := E.second Q
    let evidence : PrefixHiding.Evidence Q _ (RootReplay.selectedCode K f h A) A :=
      ⟨MembershipTape.pattern K f h A true,
        (rows.rows K f h A Q).continuation Q _ _ _ (SelectedOpening.recognize K f h A Q),
        RootReplay.scheduledWidth K f h,
        MembershipTape.pattern_law K f h A true⟩
    rw [same]
    simpa only [NativeRootHiding.treeErrorReal_eq,← width,NativePhaseHiding.delta] using
      evidence.hides Q _ _ test range

structure Security (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d)
    (K : ProtocolGrid.KeyWire F) (R : Rule) where
  efficient : B.uniformClassicalP (R.protocol (padded K f))
  targetReduction : NativeTargetHash.ClassicalTargetReduction F M f
  bind : ∀ (a : B.Attack) (sign : Bool) (k : ℕ),
    let T := ProtocolGrid.schedule K f
    Nonempty (NativePublicSecurity.Reduction M F.targetHashGame f T (fun n =>
      let P := R.protocol (padded K f)
      orient sign ((B.openingTest P a n).signedGap P n)) k)

/-- An index for applying the padded reduction to exactly the stopped
attacker's valid blocks. Statistical receiver execution is operational in
both cases. No run is conditioned on passing the public grammar. -/
private def tested (B : SenderSemantics) (R : Rule) (P : BitProtocol) : SenderSemantics where
  uniformClassicalP _ := B.uniformClassicalP (R.protocol P)
  Attack := B.Attack
  openingTest _ a n := R.restrictedTest n (B.openingTest (R.protocol P) a n)

theorem commitment {M : ComputationModel d} {B : SenderSemantics} {f : FunctionFamily d}
    {K : ProtocolGrid.KeyWire F} {R : Rule} (hf : IsPostQuantumOWF M f) (S : Security M B f K R)
    (honest : ∀ n b s r, R.valid n ((padded K f).honestTranscript n b s r) = true) :
    let P := R.protocol (padded K f)
    B.execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧ StatisticallyHiding B.execution P ∧
      CollapseBinding B.execution P := by
  let raw := padded K f
  let bridge : NativePublicSecurity.Construction M (tested B R raw) f (ProtocolGrid.schedule K f) F := {
    efficient := S.efficient
    depth := ThresholdParameters.depth
    normal := ThresholdParameters.eventual_normal.mono fun _ hn => decide_eq_true hn
    repetitions := Eventually.of_forall (ProtocolGrid.repetitionCount K f)
    maskInputWidth := ProtocolGrid.inputWidth K f
    maskOutputWidth n _ := ProtocolGrid.outputWidth K f n
    maskUniversal n _ := ProtocolGrid.maskUniversal K f n
    baseReduction := S.targetReduction
    goodTree := by
      filter_upwards [ThresholdParameters.eventual_normal] with n h
      intro A
      have phases : Phases K f n h A := ⟨fun Q => ⟨SecondIdentification.replay K f h A Q⟩⟩
      exact ⟨ScheduledSecurity.selectedIndex K f h A,phases.bounds⟩
    bind := by
      intro a sign k
      change Nonempty (NativePublicSecurity.Reduction M F.targetHashGame f (ProtocolGrid.schedule K f) (fun n =>
        let t := R.restrictedTest n (B.openingTest (R.protocol raw) a n)
        orient sign (t.shareGapSum raw n ((ProtocolGrid.schedule K f).copies.honestOpening.shareLabels t n))) k)
      have gap (n : ℕ) :=
        CompilerTarget.OpeningHybrid.stopped_numerator R raw (ProtocolGrid.schedule K f).copies.honestOpening n
          (B.openingTest (R.protocol raw) a n) sign
      simpa only [gap] using S.bind a sign k }
  obtain ⟨_,correct,hide,bind⟩ := NativePublicSecurity.commitment hf bridge
  refine ⟨S.efficient,R.perfectlyCorrect raw correct honest,R.statisticallyHiding B raw hide,?_⟩
  intro a
  change Negligible (fun n => ENNReal.ofReal |(B.openingTest (R.protocol raw) a n).signedGap
    (R.protocol raw) n|)
  have validBlocks := bind a
  change Negligible (fun n => ENNReal.ofReal |(R.restrictedTest n
    (B.openingTest (R.protocol raw) a n)).signedGap raw n|) at validBlocks
  simpa only [Rule.restricted_gap] using validBlocks

end
end OwfCommit.StoppedSecurity
