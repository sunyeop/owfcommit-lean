import OwfCommit.Arguments.Verifiers.ActiveVerifier

/-! A verifier may issue its challenge by reading the environment of its
finite quantum word. The private state keeps the corresponding conditional
channel. The fair guess flag remains a separate workspace wire. -/
namespace OwfCommit.ActiveVerifierQuantum

open Matrix ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition MatrixGuess MatrixSessionHybrid VerifiedSimulation
open scoped BigOperators Classical ENNReal Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def classify {d : ℕ} (I : Instrument Unit d) (read : Fin (I.rank ()) → Bool) : Instrument (Option Bool) d where
  rank _ := I.rank ()
  kraus o j := if o = some (read j) then I.kraus () j else 0
  complete := by
    rw [Finset.sum_comm]
    have h := I.complete
    rw [Fintype.sum_unique] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    cases read j <;> simp

theorem classified_branch {d r : ℕ} (I : Instrument Unit d) (read : Fin (I.rank ()) → Bool)
    (o : Option Bool) (ρ : JointOperator d r) :
    (classify I read).branch o ρ = ∑ j : Fin (I.rank ()),
      if o = some (read j) then extendReference d r (I.kraus () j) * ρ * (extendReference d r (I.kraus () j))ᴴ
        else 0 := by
  unfold Instrument.branch
  apply Finset.sum_congr rfl
  intro j _
  change extendReference d r (if o = some (read j) then I.kraus () j else 0) * ρ *
    (extendReference d r (if o = some (read j) then I.kraus () j else 0))ᴴ = _
  split <;> simp_all

theorem classified_total {d r : ℕ} (I : Instrument Unit d) (read : Fin (I.rank ()) → Bool)
    (ρ : JointOperator d r) :
    (classify I read).branch (some false) ρ + (classify I read).branch (some true) ρ = I.branch () ρ := by
  rw [classified_branch,classified_branch,← Finset.sum_add_distrib]
  unfold Instrument.branch
  apply Finset.sum_congr rfl
  intro j _
  cases read j <;> simp

structure Code where
  channel : OperationalVerifierChannel.Code
  read : Fin (channel.channel.rank ()) → Bool

/-- The code measures the environment in the computational basis. Its
classical read function determines which challenge to send. -/
def challenge (A : Code) (d : ℕ) : Instrument (Option Bool) d :=
  if eq : d = A.channel.memory then eq.symm ▸ classify A.channel.channel A.read
    else sample (PMF.pure (some false)) d

open private OwfCommit.ActiveVerifier.pure_branch OwfCommit.ActiveVerifier.session_constant from OwfCommit.Arguments.Verifiers.ActiveVerifier

theorem challenge_no_abort (A : Code) (d : ℕ) {r : ℕ} (ρ : JointOperator d r) :
    (challenge A d).branch none ρ = 0 := by
  by_cases eq : d = A.channel.memory
  · subst d
    rw [challenge,dite_eq_left rfl,classified_branch]
    simp
  · rw [challenge,dite_eq_right eq,OwfCommit.ActiveVerifier.pure_branch]
    rfl

theorem challenge_total (A : Code) (d : ℕ) {r : ℕ} (ρ : JointOperator d r) :
    (challenge A d).branch (some false) ρ + (challenge A d).branch (some true) ρ =
      (OperationalVerifier.actual A.channel d).branch () ρ := by
  by_cases eq : d = A.channel.memory
  · subst d
    rw [challenge,dite_eq_left rfl,OperationalVerifier.actual,dite_eq_left rfl]
    exact classified_total ..
  · rw [challenge,dite_eq_right eq,OwfCommit.ActiveVerifier.pure_branch,
      OwfCommit.ActiveVerifier.pure_branch,OperationalVerifier.actual,dite_eq_right eq]
    simp [VerifierScope.paddedIdentity_branch]

def logic {d : ℕ} (A : Code) (P : BitProtocol) (n h w : ℕ) : WireLogic P n h d where
  pre := {
    History := Commitments h
    start := fun _ => []
    step := fun _ _ => ActiveVerifier.step P n w d
    advance := fun i saved u => Function.update saved ((edgeOrder h).get i) (ActiveVerifier.transcript u)
    challenge := fun _ => challenge A d }
  commitments := id
  deliver := fun _ _ => SequentialVerifier.identity d
  abortView := fun _ => SequentialVerifier.identity d

def native (width : ℕ → ℕ) : NativePrograms where
  Verifier := Code
  round A P n h _ _ _ := logic A P n h (width n)

open private OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.fullFamily OwfCommit.VerifiedSimulation.Replies.cycleFamily from OwfCommit.Simulation.VerifiedSimulation
open private OwfCommit.VerifierScopeWitness.mix_constant from OwfCommit.Model.VerifierScopeWitness
open private OwfCommit.HonestChallenge.Strategy.update from OwfCommit.Arguments.Graph.HonestChallenge

private theorem reply (A : Code) (P : BitProtocol) {n h d w : ℕ} (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C)
    (hist : (logic (d := d) A P n h w).pre.Context) (live : hist.2 = false) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((logic A P n h w).replies G)
      guess C tapes hist).branch true ρ = (challenge A d).branch (some guess.isNone) ρ := by
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,live,Bool.false_eq_true,ite_false]
  rw [thenBranch_branch,Fintype.sum_option,Fintype.sum_bool]
  cases guess <;> simp [WireLogic.replies,logic,mark_branch,challenge_no_abort]

private theorem compile_live (A : Code) (P : BitProtocol) {n h d w : ℕ} (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C)
    (bits : Fin (entries h) → Bool) (indices : List (Fin (entries h)))
    (hist : (logic (d := d) A P n h w).pre.Context) (live : hist.2 = false) {r : ℕ} (ρ : JointOperator d r) :
    let W := logic (d := d) A P n h w
    let E := W.pre.engine guess.isNone
    let finish := OwfCommit.VerifiedSimulation.Replies.measuredReply (W.replies G) guess C tapes
    (TranscriptInstrument.compile (E.plan C tapes) bits indices hist finish).branch true ρ =
      (challenge A d).branch (some guess.isNone) ρ := by
  dsimp only
  induction indices generalizing hist with
  | nil => exact reply A P G guess C tapes hist live ρ
  | cons i rest ih =>
    rw [TranscriptInstrument.compile,OwfCommit.TranscriptInstrument.tree]
    apply OwfCommit.ActiveVerifier.session_constant P n w (bits i) _ _ true ρ _
    intro u ok
    rw [show PublicTrace.aborted u = false from ok]
    apply ih
    change (hist.2 || PublicTrace.aborted u) = false
    simp [live,ok]

private theorem trial (A : Code) (P : BitProtocol) {n h d w : ℕ} (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C)
    (input : Graph h) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((logic (d := d) A P n h w).replies G)
      guess C tapes input).branch true ρ = (challenge A d).branch (some guess.isNone) ρ := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial
  exact compile_live A P G guess C tapes _ _ _ rfl ρ

theorem matched (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    ((native width).matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ =
      (1/2 : ℝ) • (OperationalVerifier.actual A.channel J.d).branch () ρ := by
  let R := (logic (d := J.d) A P J.n J.h (width J.n)).replies J.graph
  let μ := PermutationDecoder.fromBits J.h J.n
  let F := OwfCommit.VerifiedSimulation.Replies.fullFamily R J.graph μ
  let C := OwfCommit.VerifiedSimulation.Replies.cycleFamily R μ
    (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
  have full : F.branch true ρ = (challenge A J.d).branch (some false) ρ :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  have cycle : C.branch true ρ = (challenge A J.d).branch (some true) ρ :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  change (mix (PMF.uniformOfFintype Bool) (fun g => if g then C else F)).branch true ρ = _
  rw [mix_branch,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,full,cycle,PMF.uniformOfFintype_apply,Fintype.card_bool,
    ENNReal.toReal_inv,Nat.cast_ofNat,ENNReal.toReal_ofNat,one_div]
  rw [← smul_add,add_comm,challenge_total]

open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality

private theorem private_matched (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) (ρ : Operator J.d) :
    KrausEquality.privateAction (((native width).matchedInstrument A P J.n J.h J.graph J.d J.i).kraus true) ρ =
      (1/2 : ℝ) • KrausEquality.privateAction ((OperationalVerifier.actual A.channel J.d).kraus ()) ρ := by
  let I := (native width).matchedInstrument A P J.n J.h J.graph J.d J.i
  let K := OperationalVerifier.actual A.channel J.d
  have left := OwfCommit.KrausEquality.action_tensor (I.kraus true) ρ (1 : Operator 1)
  have right := OwfCommit.KrausEquality.action_tensor (K.kraus ()) ρ (1 : Operator 1)
  change I.branch true (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (I.kraus true) ρ ⊗ₖ (1 : Operator 1) at left
  change K.branch () (ρ ⊗ₖ (1 : Operator 1)) =
    KrausEquality.privateAction (K.kraus ()) ρ ⊗ₖ (1 : Operator 1) at right
  rw [show I.branch true (ρ ⊗ₖ (1 : Operator 1)) = (1/2 : ℝ) • K.branch () (ρ ⊗ₖ (1 : Operator 1)) from
    matched width P A J _, right] at left
  ext a b : 1
  have point := congrArg (fun M : JointOperator J.d 1 => M (a,0) (b,0)) left.symm
  simpa [Matrix.kronecker_apply] using point

def generated (width : ℕ → ℕ) : MeasuredSimulator.Generated (native width) where
  compiler A := OperationalVerifier.generated.compiler A.channel
  program A J := OperationalVerifier.generated.program A.channel J
  emitted A J := OperationalVerifier.generated.emitted A.channel J
  valid A J := OperationalVerifier.generated.valid A.channel J

def registration (width : ℕ → ℕ) (P : BitProtocol) : MeasuredSimulator.Registration (native width) P :=
  (generated width).exact (fun A J i j => by
    let ρ : Operator J.d := Matrix.single i j 1
    change KrausEquality.privateAction (KrausEquality.matchedKraus
      ((OperationalVerifier.physical A.channel J.d).circuit (OperationalVerifier.preserves A.channel J.d))) ρ = _
    rw [private_matched width P]
    exact (OperationalVerifier.measured A.channel J ρ).trans (OperationalVerifier.native_private A.channel J ρ))

end
end OwfCommit.ActiveVerifierQuantum
