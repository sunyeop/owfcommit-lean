import OwfCommit.Arguments.Verifiers.OperationalVerifierRegistered

/-! The fixed-word verifier family aborts at its first receiver operation.
The measured registration therefore works for every commitment protocol,
including protocols with positive commitment round counts. -/
namespace OwfCommit.ProtocolVerifier

open Matrix ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition MatrixSessionHybrid VerifiedSimulation
open OperationalVerifierChannel OperationalVerifier
open scoped BigOperators Classical ENNReal Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifierScopeWitness.mix_constant
  OwfCommit.VerifierScopeWitness.abort_branch from OwfCommit.Model.VerifierScopeWitness

private theorem taped_constant {Ω : Type} [Fintype Ω] {n d r : ℕ}
    (P : BitProtocol) (S : Step d) (b : Bool) (s : Bits (P.senderCoins n))
    (k : ℕ) (history : Transcript) (next : PublicTrace (↥S.messages) k → Instrument Ω d) (z : Ω)
    (ρ σ : JointOperator d r)
    (abort : ∀ tr msg c, (S.instrument tr msg).branch c ρ = if c.isNone then ρ else 0)
    (constant : ∀ trace, (next trace).branch z ρ = σ) :
    (OwfCommit.TranscriptInstrument.taped P n S b s k history next).branch z ρ = σ := by
  cases k with
  | zero => exact constant ()
  | succ k =>
    rw [OwfCommit.TranscriptInstrument.taped,thenBranch_branch,Fintype.sum_option]
    simp [abort,constant]

private theorem session_constant {Ω : Type} [Fintype Ω] {n d r : ℕ}
    (P : BitProtocol) (S : Step d) (b : Bool) (s : Option (Bits (P.senderCoins n)))
    (next : PublicTrace (↥S.messages) (P.rounds n) → Instrument Ω d) (z : Ω)
    (ρ σ : JointOperator d r)
    (abort : ∀ tr msg c, (S.instrument tr msg).branch c ρ = if c.isNone then ρ else 0)
    (constant : ∀ trace, (next trace).branch z ρ = σ) :
    (OwfCommit.TranscriptInstrument.session P n S b s next).branch z ρ = σ := by
  cases s with
  | some tape => exact taped_constant P S b tape _ [] next z ρ σ abort constant
  | none =>
    exact OwfCommit.VerifierScopeWitness.mix_constant _ _ z ρ σ
      (fun tape => taped_constant P S b tape _ [] next z ρ σ abort constant)

/-- An immediately aborting receiver retains its state. A common terminal
branch result survives all choices of public history, tapes and session counts. -/
theorem compile_abort_constant {Ω H : Type} [Fintype Ω] {P : BitProtocol} {n m d r₀ r : ℕ}
    (D : Plan P n m d r₀ H) (bits : Fin m → Bool) (indices : List (Fin m))
    (history : H) (finish : H → Instrument Ω d) (z : Ω) (ρ σ : JointOperator d r)
    (abort : ∀ i h tr msg c, ((D.step i h).instrument tr msg).branch c ρ =
      if c.isNone then ρ else 0)
    (constant : ∀ h, (finish h).branch z ρ = σ) :
    (TranscriptInstrument.compile D bits indices history finish).branch z ρ = σ := by
  unfold TranscriptInstrument.compile
  induction indices generalizing history with
  | nil => exact constant _
  | cons i rest ih =>
    rw [OwfCommit.TranscriptInstrument.tree]
    apply session_constant P (D.step i history) (bits i) (D.retained i) _ z ρ σ (abort i history)
    intro trace
    dsimp only
    split
    · exact constant _
    · exact ih _

open private OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredReply OwfCommit.VerifiedSimulation.Replies.fullFamily
  OwfCommit.VerifiedSimulation.Replies.cycleFamily from OwfCommit.Simulation.VerifiedSimulation

private theorem reply (P : BitProtocol) {n h d : ℕ} (I : Instrument Unit d) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : MatrixGuess.CycleTapes P n C)
    (hist : (logic I P n h).pre.Context) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((logic I P n h).replies G)
      guess C tapes hist).branch true ρ = if guess.isSome then I.branch () ρ else 0 := by
  cases hh : hist.2 <;> cases guess <;>
    simp [OwfCommit.VerifiedSimulation.Replies.measuredReply,hh,thenBranch_branch,Fintype.sum_option,
      WireLogic.replies,logic,OwfCommit.VerifierScopeWitness.abort_branch,mark_branch]

private theorem trial (P : BitProtocol) {n h d : ℕ} (I : Instrument Unit d) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : MatrixGuess.CycleTapes P n C)
    (input : Graph h) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((logic I P n h).replies G)
      guess C tapes input).branch true ρ = if guess.isSome then I.branch () ρ else 0 := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial
  apply compile_abort_constant
  · intro i hist tr msg c
    change (sample (PMF.pure none) d).branch c ρ = _
    rw [sample_branch]
    cases c <;> simp
  · exact fun hist => reply P I G guess C tapes hist ρ

theorem native_match (P : BitProtocol) (A : Code) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ =
      (1/2 : ℝ) • (actual A J.d).branch () ρ := by
  let I := actual A J.d
  let R := (logic I P J.n J.h).replies J.graph
  let μ := PermutationDecoder.fromBits J.h J.n
  let F := OwfCommit.VerifiedSimulation.Replies.fullFamily R J.graph μ
  let C := OwfCommit.VerifiedSimulation.Replies.cycleFamily R μ
    (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
  have full : F.branch true ρ = I.branch () ρ :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  have cycle : C.branch true ρ = 0 :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  change (mix (PMF.uniformOfFintype Bool) (fun g => if g then C else F)).branch true ρ = _
  rw [mix_branch,Fintype.sum_bool]
  simp [full,cycle,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,one_div,I]

open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality

theorem native_private (P : BitProtocol) (A : Code) (J : Round) (ρ : Operator J.d) :
    KrausEquality.privateAction ((native.matchedInstrument A P J.n J.h J.graph J.d J.i).kraus true) ρ =
      (1/2 : ℝ) • KrausEquality.privateAction ((actual A J.d).kraus ()) ρ := by
  let I := native.matchedInstrument A P J.n J.h J.graph J.d J.i
  let K := actual A J.d
  have left := OwfCommit.KrausEquality.action_tensor (I.kraus true) ρ (1 : Operator 1)
  have right := OwfCommit.KrausEquality.action_tensor (K.kraus ()) ρ (1 : Operator 1)
  change I.branch true (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (I.kraus true) ρ ⊗ₖ (1 : Operator 1) at left
  change K.branch () (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (K.kraus ()) ρ ⊗ₖ (1 : Operator 1) at right
  rw [show I.branch true (ρ ⊗ₖ (1 : Operator 1)) = (1/2 : ℝ) • K.branch () (ρ ⊗ₖ (1 : Operator 1)) from
    native_match P A J _, right] at left
  ext a b : 1
  have point := congrArg (fun M : JointOperator J.d 1 => M (a,0) (b,0)) left.symm
  simpa [Matrix.kronecker_apply] using point

theorem measured (P : BitProtocol) (A : Code) (J : Round) (ρ : Operator J.d) :
    KrausEquality.privateAction (KrausEquality.matchedKraus ((physical A J.d).circuit (preserves A J.d))) ρ =
      KrausEquality.privateAction ((native.matchedInstrument A P J.n J.h J.graph J.d J.i).kraus true) ρ := by
  rw [native_private P]
  exact (OperationalVerifier.measured A J ρ).trans (OperationalVerifier.native_private A J ρ)

/-- The same emitted circuit is an exact measured registration against the
native aborting verifier for this commitment protocol. -/
def registrationFor (P : BitProtocol) : MeasuredSimulator.Registration native P :=
  generated.exact (fun A J i j => measured P A J (Matrix.single i j 1))

end
end OwfCommit.ProtocolVerifier
