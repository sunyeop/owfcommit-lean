import PublicStopHiding
import PublicStopBinding
import V19Theorem
import V19RootReplay
import V19CompletedRows
import V19SelectedRootRead
import V19SecondIdentification
import CompilerOpeningTests

/-! Apply the v19 reduction to the subnormalized state on valid public
histories of the stopped protocol. The sender and distinguisher are the
attack on that protocol; no attacker for a different protocol is assumed. -/
namespace OwfCommit.V19StoppedSecurity
open TreeArgument PublicStop Filter
open ArgumentReduction ArgumentTheorem VerifiedSimulation
noncomputable section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

abbrev padded (K : V19Grid.KeyWire F) (f : FunctionFamily d) := protocol (V19Grid.schedule K f)

structure Phases (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (h : V19Parameters.output n 0 < n) (A : TreeThresholds (f n) (V19Parameters.depth n)) : Prop where
  second : ∀ {messages : Finset Message} (Q : ClassicalInteraction.ReplyPolicy messages), Nonempty
    (V19CompletedRows.Replay K f h A Q)

theorem Phases.bounds {K : V19Grid.KeyWire F} {f : FunctionFamily d} {n h A}
    (E : Phases K f n h A) (j : Fin ((V19Grid.schedule K f).repetitionsPred n+1)) :
    TreePhaseBounds (V19Grid.schedule K f) F n (V19Theorem.selectedIndex K f h A) j := by
  have width : (V19Grid.schedule K f).inputPred n+1 = F.targetHashGame.width n :=
    V19Grid.inputWidth K f n (by omega)
  have same : (V19Grid.schedule K f).tree n (V19Theorem.selectedIndex K f h A) j =
      V19RootReplay.selectedCode K f h A := V19Grid.repetition_same_code K f n _ j 0
  constructor
  · intro messages Q
    let P := V19FirstIdentification.schedule K f h A
    have completed := V19SelectedRootRead.completed K f h A Q
    have H := V19RootReplay.firstEvidence Q _ A (V19RootReplay.scheduledWidth K f h) (P.localRun Q)
      (V19FirstRows.rows K f h A Q _ completed)
    rw [same]
    simpa only [NativeRootHiding.treeErrorReal_eq,← width,NativePhaseHiding.delta] using H.hides
  · intro messages Q test range
    obtain ⟨rows⟩ := E.second Q
    let evidence : V19PrefixHiding.Evidence Q _ (V19RootReplay.selectedCode K f h A) A :=
      ⟨V19MembershipTape.pattern K f h A true,
        (rows.rows K f h A Q).continuation Q _ _ _ (V19SelectedOpening.recognize K f h A Q),
        V19RootReplay.scheduledWidth K f h,
        V19MembershipTape.pattern_law K f h A true⟩
    rw [same]
    simpa only [NativeRootHiding.treeErrorReal_eq,← width,NativePhaseHiding.delta] using
      evidence.hides Q _ _ test range

structure Security (M : ComputationModel d) (B : SenderSemantics) (f : FunctionFamily d)
    (K : V19Grid.KeyWire F) (R : Rule) where
  efficient : B.uniformClassicalP (R.protocol (padded K f))
  targetReduction : NativeTargetHash.ClassicalTargetReduction F M f
  bind : ∀ (a : B.Attack) (sign : Bool) (k : ℕ),
    let T := V19Grid.schedule K f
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
    {K : V19Grid.KeyWire F} {R : Rule} (hf : IsPostQuantumOWF M f) (S : Security M B f K R)
    (honest : ∀ n b s r, R.valid n ((padded K f).honestTranscript n b s r) = true) :
    let P := R.protocol (padded K f)
    B.execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧ StatisticallyHiding B.execution P ∧
      CollapseBinding B.execution P := by
  let raw := padded K f
  let bridge : NativePublicSecurity.Construction M (tested B R raw) f (V19Grid.schedule K f) F := {
    efficient := S.efficient
    depth := V19Parameters.depth
    normal := V19Parameters.eventual_normal.mono fun _ hn => decide_eq_true hn
    repetitions := Eventually.of_forall (V19Grid.repetitionCount K f)
    maskInputWidth := V19Grid.inputWidth K f
    maskOutputWidth n _ := V19Grid.outputWidth K f n
    maskUniversal n _ := V19Grid.maskUniversal K f n
    baseReduction := S.targetReduction
    goodTree := by
      filter_upwards [V19Parameters.eventual_normal] with n h
      intro A
      have phases : Phases K f n h A := ⟨fun Q => ⟨V19SecondIdentification.replay K f h A Q⟩⟩
      exact ⟨V19Theorem.selectedIndex K f h A,phases.bounds⟩
    bind := by
      intro a sign k
      change Nonempty (NativePublicSecurity.Reduction M F.targetHashGame f (V19Grid.schedule K f) (fun n =>
        let t := R.restrictedTest n (B.openingTest (R.protocol raw) a n)
        orient sign (t.shareGapSum raw n ((V19Grid.schedule K f).copies.honestOpening.shareLabels t n))) k)
      have gap (n : ℕ) :=
        CompilerTarget.OpeningHybrid.stopped_numerator R raw (V19Grid.schedule K f).copies.honestOpening n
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
end OwfCommit.V19StoppedSecurity
