import OwfCommit.Arguments.CertifiedArgument
import OwfCommit.Commitment.TwoPhaseReplay

/-!
# Commitment and argument security from tree bounds

The hiding hypothesis uses one component satisfying both phase bounds across all repetitions.
Combine it with the mask and binding hypotheses to obtain the commitment used in each graph
edge session.
-/
namespace OwfCommit.TreeArgument

open Filter ClassicalInteraction SharedCommitment TwoPhaseCommitment
open ArgumentReduction ArgumentTheorem VerifiedSimulation
open scoped ENNReal
noncomputable section

/-- The tree sender and verifier, the two-branch transformation and the
    sequential XOR-and-repetition protocol use the same public bits on the wire. -/
abbrev protocol (T : Schedule) := T.copies.protocol

def copyError (F : NativeTargetHash.Family) (n : ℕ) : ℝ≥0∞ :=
  4 * treeHidingError (F.targetHashGame.width n) + maskHidingError (F.width n - F.outputWidth n)

def treeErrorReal (F : NativeTargetHash.Family) (n : ℕ) : ℝ :=
  (treeHidingError (F.targetHashGame.width n)).toReal

private def maskErrorReal (F : NativeTargetHash.Family) (n : ℕ) : ℝ :=
  Real.exp (-(Real.log 2 / 2) * (F.width n - F.outputWidth n : ℕ))

private theorem ofReal_copyError (F : NativeTargetHash.Family) (n : ℕ) :
    ENNReal.ofReal (2 * treeErrorReal F n + maskErrorReal F n + 2 * treeErrorReal F n) =
      copyError F n := by
  have finite : treeHidingError (F.targetHashGame.width n) ≠ ⊤ := by
    simp [treeHidingError, expEnvelope]
  have e : 0 ≤ treeErrorReal F n := ENNReal.toReal_nonneg
  have m : 0 ≤ maskErrorReal F n := (Real.exp_pos _).le
  have h : 2 * treeErrorReal F n + maskErrorReal F n + 2 * treeErrorReal F n =
      4 * treeErrorReal F n + maskErrorReal F n := by ring
  rw [h, ENNReal.ofReal_add (by positivity) m, ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
  simp only [treeErrorReal, ENNReal.ofReal_toReal finite, maskErrorReal, copyError,
    maskHidingError, expEnvelope]

/-- The two statistical estimates concern the actual first private output
and the checked second continuation with its original mass. -/
structure TreePhaseBounds (T : Schedule) (F : NativeTargetHash.Family) (n : ℕ)
    (i : Fin (T.componentsPred n + 1)) (j : Fin (T.repetitionsPred n + 1)) : Prop where
  first : ∀ {messages : Finset Message} (Q : ReplyPolicy messages),
    MaskHiding.totalVariation (TwoPhaseReplay.firstPrior (T.tree n i j) Q)
      (AdaptiveMask.ideal (TwoPhaseReplay.firstViewMass (T.tree n i j) Q)) ≤ treeErrorReal F n
  second : ∀ {messages : Finset Message} (Q : ReplyPolicy messages) (test : SharedHiding.Outcome → ℝ),
    (∀ z, test z ∈ Set.Icc (0 : ℝ) 1) →
    |SharedHiding.mean (fun s : Bits ((T.setup n).senderCoins (T.treeSender n)) =>
      SharedHiding.play Q ((T.tree n i j).firstSend ((T.setup n).senderTreeTape s))
        (fun _ _ => 0) (T.firstRounds n)
        (TwoPhaseReplay.openedBranchGap (T.setup n) (T.tree n i j) Q test false true s) [])| ≤
      2 * treeErrorReal F n

/-- Protocol-specific premises, restricted to the scheduled tree code. The
    tree-phase bounds use one good threshold in all repetitions. The signed
    gaps refer to the shares read by the generated wire decoder. -/
structure TreeParameters {d} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (T : Schedule) (F : NativeTargetHash.Family) where
  efficient : B.execution.uniformClassicalP (protocol T)
  depth : ℕ → ℕ
  normal : ∀ᶠ n in atTop, T.copies.normal n = true
  repetitions : ∀ᶠ n in atTop, T.copies.repetitionsPred n + 1 = SequentialSoundness.logSquaredRounds n
  maskInputWidth : ∀ n, 1 ≤ n → T.inputPred n + 1 = F.width n
  maskOutputWidth : ∀ n, 1 ≤ n → (T.setup n).outputWidth = F.outputWidth n
  maskUniversal : ∀ n, 1 ≤ n → MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash (T.setup n))
  baseReduction : NativeTargetHash.ClassicalTargetReduction F M f
  goodTree : ∀ᶠ n in atTop, TreeThresholds (f n) (depth n) →
    ∃ good : Fin (T.componentsPred n + 1), ∀ j, TreePhaseBounds T F n good j

/-- Binding reductions for this tree and its serialized opening test. -/
structure TreeHypotheses {d} (M : ComputationModel d) (B : SenderSemantics)
    (f : FunctionFamily d) (T : Schedule) (F : NativeTargetHash.Family)
    extends TreeParameters M B f T F where
  reductions : ∀ (A : B.execution.Attack) (sign : Bool) (k : ℕ), Nonempty
    (BindingEstimates M f (fun n => let t := B.execution.openingTest (protocol T) A n
      orient sign (t.shareGapSum (protocol T) n (T.copies.honestOpening.shareLabels t n))) F.targetHashGame k)

/-- The statistical bound of one copy uses the two tree phases and the
two-universal mask at the given packet widths. -/
theorem copyBound_of_phases {T : Schedule} {F : NativeTargetHash.Family}
    (n : ℕ) (i : Fin (T.componentsPred n + 1)) (j : Fin (T.repetitionsPred n + 1))
    (inputWidth : T.inputPred n + 1 = F.width n)
    (outputWidth : (T.setup n).outputWidth = F.outputWidth n)
    (universal : MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash (T.setup n)))
    (phases : TreePhaseBounds T F n i j) :
    ClassicalTranscriptBound (SharedHiding.copyProtocol T.copies n ((T.copies.pair n).symm (i,j)))
      n (copyError F n) := by
  rw [TwoPhaseReplay.scheduled_protocol]
  have compression : F.outputWidth n ≤ F.width n :=
    Nat.mul_le_mul_left _ (F.compresses n).le
  have width : T.inputPred n + 1 = (T.setup n).outputWidth + (F.width n - F.outputWidth n) := by
    rw [inputWidth, outputWidth]
    omega
  have hash (k : Bits (T.setup n).keyWidth) : MaskHiding.totalVariation
      (MaskHiding.law (TwoPhaseReplay.packetHash (T.setup n) k)
        (TwoPhaseReplay.packetBitHash (T.setup n)) false)
      (MaskHiding.law (TwoPhaseReplay.packetHash (T.setup n) k)
        (TwoPhaseReplay.packetBitHash (T.setup n)) true) ≤ maskErrorReal F n := by
    simpa only [MaskHiding.sqrt_card_bits_eq_exp width, maskErrorReal] using
      MaskHiding.totalVariation_law_le (TwoPhaseReplay.packetHash (T.setup n) k) universal
  rw [← ofReal_copyError]
  exact TwoPhaseReplay.classicalTranscriptBound (T.setup n) (T.tree n i j) n
    (Real.exp_pos _).le phases.first hash phases.second

theorem TreeHypotheses.copyBound {d M B f T F} (cert : TreeHypotheses (d := d) M B f T F)
    (n : ℕ) (hn : 1 ≤ n) (i : Fin (T.componentsPred n + 1)) (j : Fin (T.repetitionsPred n + 1))
    (phases : TreePhaseBounds T F n i j) :
    ClassicalTranscriptBound (SharedHiding.copyProtocol T.copies n ((T.copies.pair n).symm (i,j)))
      n (copyError F n) :=
  copyBound_of_phases n i j (cert.maskInputWidth n hn) (cert.maskOutputWidth n hn)
    (cert.maskUniversal n hn) phases

/-- The actual good copy follows from the two tree-phase bounds, including
the adaptive key and branch selection of the scheduled sender. -/
theorem TreeHypotheses.goodCopy {d M B f T F} (cert : TreeHypotheses (d := d) M B f T F) :
    ∀ᶠ n in atTop, TreeThresholds (f n) (cert.depth n) →
      ∃ good : Fin (T.copies.componentsPred n+1), ∀ j : Fin (T.copies.repetitionsPred n+1),
        ClassicalTranscriptBound (SharedHiding.copyProtocol T.copies n ((T.copies.pair n).symm (good,j)))
          n (copyError F n) := by
  filter_upwards [cert.goodTree, eventually_ge_atTop (1 : ℕ)] with n h hn
  intro thresholds
  obtain ⟨good, phases⟩ := h thresholds
  exact ⟨good, fun j => cert.copyBound n hn good j (phases j)⟩

def TreeHypotheses.construction {d M B f T F}
    (cert : TreeHypotheses (d := d) M B f T F) :
    NativeConstruction M B f (protocol T) F where
  efficient := cert.efficient
  honestOpening := T.copies.honestOpening
  treeDepth := cert.depth
  repeats n := T.copies.repetitionsPred n + 1
  repeatBound := ⟨2,cert.repetitions.mono fun n h => h ▸ SequentialSoundness.logSquaredRounds_le n⟩
  reductions := cert.reductions
  baseReduction := cert.baseReduction
  transcriptBound := by
    filter_upwards [cert.normal,cert.goodCopy] with n hn h
    intro thresholds
    obtain ⟨good,hgood⟩ := h thresholds
    exact SharedHiding.transcriptBound T.copies n hn good hgood

/-- The bit-commitment theorem for the serialized tree protocol. -/
theorem commitment {d M B f T F} (hf : IsPostQuantumOWF (d := d) M f)
    (cert : TreeHypotheses M B f T F) :
    B.execution.uniformClassicalP (protocol T) ∧ PerfectlyCorrect (protocol T) ∧
    StatisticallyHiding B.execution (protocol T) ∧ CollapseBinding B.execution (protocol T) :=
  cert.construction.security hf

theorem commitment_of_construction {d : ℕ → ℕ} (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ T F, Nonempty (TreeHypotheses M B f T F)) : MainClaim M B.execution := by
  intro f hf
  obtain ⟨T,F,⟨cert⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨protocol T,commitment hf cert⟩

/-- Feed the serialized bit commitment into every graph edge session. -/
theorem argument {K R} (D : WitnessPreservingReduction K R) {d M B f T F}
    (hf : IsPostQuantumOWF (d := d) M f) (cert : TreeHypotheses M B f T F)
    (U : ProverInstruments.Family R) (L : CircuitSoundness.Compilation D U B.execution (protocol T))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (protocol T))
    {H : HonestClocks} (honest : HonestAccounting D (protocol T) H) :
    CertifiedArgument.Conclusion D U B.execution H (protocol T) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  CertifiedArgument.argument D hf cert.construction U L N backend honest

end
end OwfCommit.TreeArgument
