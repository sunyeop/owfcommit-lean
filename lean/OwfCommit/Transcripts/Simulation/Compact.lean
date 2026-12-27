import OwfCommit.Transcripts.Simulation.Full
import OwfCommit.Transcripts.Simulation.Recovery
import OwfCommit.Protocol.Traffic.CompactVerifier

/-!
# Exact marginal of the compact source protocol

The original simulator's time bound applies to its retained state. When a
decoder of this state predicts the monitored value with certainty on the
real arm, a single final readout also gives the correct real joint view.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction VerifiedSimulation HamiltonianProtocol Matrix
open RelationExecution ArgumentReduction OutputChannel CompiledViews
open CompactReceiver
open scoped ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {K R} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
  (P : BitProtocol) (V : N.Verifier) (n : ℕ) (X : TrueSample R)
  {m : ℕ} (δ : Update m) (a : Fin m)

local notation "A₀" => N.toWire F L
local notation "W₀" => model D (N.approxSchedule F L rounds).model
local notation "v₀" => (W₀).views P V V n X

private theorem real_eq :
    (show Operator (X.privateDim*X.referenceDim) from
      ((model D (SampledHonest.programsWith A₀ (A₀).canonicalDilation).schedule.model).views
        P V V n X).state false) =
      (show Operator (X.privateDim*X.referenceDim) from (v₀).state false) := by
  let U := (SampledHonest.programsWith A₀ (A₀).canonicalDilation).schedule.model
  let W := (N.approxSchedule F L rounds).model
  have same (Y : VerifierSimulation.TrueInput) :
      (show Operator (Y.privateDim*Y.referenceDim) from (U.views P V V n Y).state false) =
      (show Operator (Y.privateDim*Y.referenceDim) from (W.views P V V n Y).state false) := by
    have eq : U.real V P n Y.vertices Y.graph Y.witness Y.privateDim =
        W.real V P n Y.vertices Y.graph Y.witness Y.privateDim := by
      apply congrArg SequentialVerifier.sequence
      apply congrArg List.ofFn
      funext i
      exact (CompactVerifier.realRound_wire F L N V P n Y.vertices
        Y.graph Y.witness Y.privateDim i).symm
    exact congrArg (fun I : Instrument Unit Y.privateDim =>
      jointToOperator (I.branch () Y.initial)) eq
  exact (CompiledViews.output D P U V V n X false).trans
    ((congrArg (readout X.statement X.privateDim X.referenceDim).apply
      (same (lifted D A₀ V n X))).trans (CompiledViews.output D P W V V n X false).symm)

/-- No test is needed and the equality holds before taking trace distance.
The original compact interaction, including its abort branch, is unchanged. -/
theorem compact_marginal :
    (withReference (discard X.privateDim m) X.referenceDim).apply
        ((sourceViews D A₀ V P n X δ a).state false) = (v₀).state false :=
  (source_marginal D A₀ V P n X δ a).trans (real_eq D F L N rounds P V n X)

/-- Reading a classical field from retained memory reproduces the
independently logged real state exactly iff it predicts the recorded value
on every nonzero diagonal outcome of the actual run. -/
theorem compact_recovery (label : Fin X.privateDim → Fin m) :
    Decodes label (sourceReal D A₀ V P n X δ a) ↔
    (show Operator ((X.privateDim*m)*X.referenceDim) from
      (Channel.mapViews v₀ (withReference (RetainedView.record label) X.referenceDim)).state false) =
      (show Operator ((X.privateDim*m)*X.referenceDim) from
        (sourceViews D A₀ V P n X δ a).state false) := by
  let σ := sourceReal D A₀ V P n X δ a
  have pos : (jointToOperator σ).PosSemidef := by
    rw [show jointToOperator σ = _ from (source_real D A₀ V P n X δ a).symm]
    exact (sourceViews D A₀ V P n X δ a).positive false
  have hσ : σ.PosSemidef := by
    have e : (jointToOperator σ).submatrix finProdFinEquiv finProdFinEquiv = σ := by
      ext i j : 1
      simp only [jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    exact e ▸ pos.submatrix finProdFinEquiv
  have marginal : jointToOperator (forget σ) = (v₀).state false :=
    (forget_discard σ).trans ((congrArg ((withReference (discard X.privateDim m)
      X.referenceDim).apply) (source_real D A₀ V P n X δ a).symm).trans
      (compact_marginal D F L N rounds P V n X δ a))
  have recov := recovery_iff label σ hσ (returned_classical _)
  rw [marginal] at recov
  rw [source_real]
  exact recov

/-- Thus the same retained-state simulator and the same error apply to
the actual joint output whenever a correct decoder is available. Neither
the decoder nor its computational cost is assumed in the main theorem. -/
theorem retained_bound
    (secure : SourceSimulator.SecureWith (R := R) W₀ P id) (C k : ℕ) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ m (δ : Update m) (a : Fin m) (label : Fin X.privateDim → Fin m),
        Decodes label (sourceReal D A₀ V P n X δ a) →
        let u := Channel.mapViews ((W₀).views P V V n X)
          (withReference (RetainedView.record label) X.referenceDim)
        u.state false = (sourceViews D A₀ V P n X δ a).state false ∧
          u.traceDistance ≤ ε n := by
  obtain ⟨ε,negl,h⟩ := secure V C k
  exact ⟨ε,negl,fun n X hx _ δ a label good =>
    ⟨(compact_recovery D F L N rounds P V n X δ a label).mp good,
      (Channel.traceDistance_mapViews_le _ _).trans (h n X hx)⟩⟩

end
end OwfCommit.TranscriptBridge
