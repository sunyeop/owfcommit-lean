import OwfCommit.Arguments.Verifiers.OperationalVerifierRegistered

/-! A verifier that follows a deterministic receiver tape, records each
commitment transcript, and issues a graph challenge. Its terminal private
channel is executed by a finite gate word. -/
namespace OwfCommit.ActiveVerifier

open Matrix ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition MatrixSessionHybrid MatrixGuess VerifiedSimulation
open scoped BigOperators Classical ENNReal Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

structure Code where
  channel : OperationalVerifierChannel.Code
  challenge : Bool

def words (w : ℕ) : Finset Message :=
  Finset.univ.image (fun x : Σ l : Fin (w+1), Bits l.val => List.ofFn x.2)

theorem mem_words {w : ℕ} {m : Message} (h : m.length ≤ w) : m ∈ words w := by
  apply Finset.mem_image.mpr
  exact ⟨⟨⟨m.length,by omega⟩,fun i => m[i.val]⟩,Finset.mem_univ _,List.ofFn_get m⟩

def response (P : BitProtocol) (n w : ℕ) (t : Transcript) (m : Message) : ↥(words w) :=
  ⟨(P.reply n (fun _ => false) t m).take w,mem_words (by simp)⟩

def step (P : BitProtocol) (n w d : ℕ) : Step d :=
  ⟨words w,fun t m => sample (PMF.pure (some (response P n w t m))) d⟩

private theorem pure_branch {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d r : ℕ}
    (o z : Ω) (ρ : JointOperator d r) :
    (sample (PMF.pure o) d).branch z ρ = if z = o then ρ else 0 := by
  rw [sample_branch]
  by_cases same : z = o <;> simp [PMF.pure_apply,same]

private theorem then_pure {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] {d r : ℕ}
    (o : Ω) (next : Ω → Instrument Ξ d) (z : Ξ) (ρ : JointOperator d r) :
    (thenBranch (sample (PMF.pure o) d) next).branch z ρ = (next o).branch z ρ := by
  rw [thenBranch_branch,Finset.sum_eq_single o]
  · rw [pure_branch,ite_eq_left rfl]
  · intro a _ different
    rw [pure_branch,ite_eq_right different,branch_zero]
  · simp

theorem never_aborts (P : BitProtocol) (n w d : ℕ) (t : Transcript) (m : Message)
    {r : ℕ} (ρ : JointOperator d r) : ((step P n w d).instrument t m).branch none ρ = 0 := by
  simp [step,pure_branch]

def transcript {w : ℕ} : {k : ℕ} → PublicTrace (↥(words w)) k → Transcript
  | 0, _ => []
  | _+1, (m, none) => [(m,[])]
  | _+1, (m, some (reply,tail)) => (m,reply.val) :: transcript tail

def trace (P : BitProtocol) (n w : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) :
    (k : ℕ) → Transcript → PublicTrace (↥(words w)) k
  | 0, _ => ()
  | k+1, t =>
    let m := P.send n b s t
    let r := response P n w t m
    (m,some (r,trace P n w b s k (t++[(m,r.val)])))

@[simp] theorem trace_aborted (P : BitProtocol) (n w : ℕ) (b : Bool) (s : Bits (P.senderCoins n))
    (k : ℕ) (t : Transcript) : PublicTrace.aborted (trace P n w b s k t) = false := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih _

theorem response_eq (P : BitProtocol) (n w : ℕ) (t : Transcript) (m : Message)
    (bounded : (P.reply n (fun _ => false) t m).length ≤ w) :
    (response P n w t m).val = P.reply n (fun _ => false) t m :=
  List.take_of_length_le bounded

theorem transcript_eq (P : BitProtocol) (n w : ℕ) (b : Bool) (s : Bits (P.senderCoins n))
    (bounded : ∀ t m, (P.reply n (fun _ => false) t m).length ≤ w) :
    transcript (trace P n w b s (P.rounds n) []) = P.honestTranscript n b s (fun _ => false) := by
  let turn (t : Transcript) : Transcript :=
    let m := P.send n b s t
    t++[(m,P.reply n (fun _ => false) t m)]
  have replay (k : ℕ) (t : Transcript) : t ++ transcript (trace P n w b s k t) = (turn^[k]) t := by
    induction k generalizing t with
    | zero => simp [transcript]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [trace,transcript,response_eq P n w _ _ (bounded _ _),List.append_assoc,List.singleton_append,turn]
        using ih (turn t)
  exact (List.nil_append _).symm.trans (replay (P.rounds n) [])

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifierScopeWitness.mix_constant from OwfCommit.Model.VerifierScopeWitness

private theorem taped_trace {Ω : Type} [Fintype Ω] {d r : ℕ}
    (P : BitProtocol) (n w : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (next : PublicTrace (↥(words w)) k → Instrument Ω d) (z : Ω) (ρ : JointOperator d r) :
    (OwfCommit.TranscriptInstrument.taped P n (step P n w d) b s k t next).branch z ρ =
      (next (trace P n w b s k t)).branch z ρ := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [OwfCommit.TranscriptInstrument.taped]
    change (thenBranch (sample (PMF.pure (some (response P n w t (P.send n b s t)))) d) _).branch z ρ = _
    rw [then_pure]
    exact ih _ _

private theorem session_constant {Ω : Type} [Fintype Ω] {d r : ℕ}
    (P : BitProtocol) (n w : ℕ) (b : Bool) (s : Option (Bits (P.senderCoins n)))
    (next : PublicTrace (↥(words w)) (P.rounds n) → Instrument Ω d) (z : Ω) (ρ σ : JointOperator d r)
    (constant : ∀ u, PublicTrace.aborted u = false → (next u).branch z ρ = σ) :
    (OwfCommit.TranscriptInstrument.session P n (step P n w d) b s next).branch z ρ = σ := by
  have known (tape : Bits (P.senderCoins n)) :
      (OwfCommit.TranscriptInstrument.taped P n (step P n w d) b tape (P.rounds n) [] next).branch z ρ = σ := by
    rw [taped_trace]
    exact constant _ (trace_aborted ..)
  cases s with
  | some tape => exact known tape
  | none => exact OwfCommit.VerifierScopeWitness.mix_constant _ _ z ρ σ known

def logic {d : ℕ} (I : Instrument Unit d) (choice : Bool) (P : BitProtocol) (n h w : ℕ) : WireLogic P n h d where
  pre := {
    History := Commitments h
    start := fun _ => []
    step := fun _ _ => step P n w d
    advance := fun i saved u => Function.update saved ((edgeOrder h).get i) (transcript u)
    challenge := fun _ => sample (PMF.pure (some choice)) d }
  commitments := id
  deliver := fun _ _ => I
  abortView := fun _ => SequentialVerifier.identity d

def native (width : ℕ → ℕ) : NativePrograms where
  Verifier := Code
  round A P n h _ d _ := logic (OperationalVerifier.actual A.channel d) A.challenge P n h (width n)

open private OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredReply OwfCommit.VerifiedSimulation.Replies.fullFamily
  OwfCommit.VerifiedSimulation.Replies.cycleFamily from OwfCommit.Simulation.VerifiedSimulation

private theorem reply (P : BitProtocol) {n h d w : ℕ} (I : Instrument Unit d) (b : Bool) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : MatrixGuess.CycleTapes P n C)
    (hist : (logic I b P n h w).pre.Context) (live : hist.2 = false) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((logic I b P n h w).replies G)
      guess C tapes hist).branch true ρ = if guess.isNone = b then I.branch () ρ else 0 := by
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,live,Bool.false_eq_true,ite_false]
  change (thenBranch (sample (PMF.pure (some b)) d) _).branch true ρ = _
  rw [then_pure]
  cases guess <;> cases b <;> simp [WireLogic.replies,logic,mark_branch]

open private OwfCommit.HonestChallenge.Strategy.update from OwfCommit.Arguments.Graph.HonestChallenge

private theorem compile_live (P : BitProtocol) {n h d w : ℕ} (I : Instrument Unit d) (b : Bool)
    (G : Graph h) (guess : Option (Relabeling h)) (C : Cycle h) (tapes : MatrixGuess.CycleTapes P n C)
    (bits : Fin (entries h) → Bool) (indices : List (Fin (entries h)))
    (hist : (logic I b P n h w).pre.Context) (live : hist.2 = false) {r : ℕ} (ρ : JointOperator d r) :
    let W := logic I b P n h w
    let E := W.pre.engine guess.isNone
    let finish := OwfCommit.VerifiedSimulation.Replies.measuredReply (W.replies G) guess C tapes
    (TranscriptInstrument.compile (E.plan C tapes) bits indices hist finish).branch true ρ =
      if guess.isNone = b then I.branch () ρ else 0 := by
  dsimp only
  induction indices generalizing hist with
  | nil => exact reply P I b G guess C tapes hist live ρ
  | cons i rest ih =>
    rw [TranscriptInstrument.compile,OwfCommit.TranscriptInstrument.tree]
    apply session_constant P n w (bits i) _ _ true ρ _
    intro u ok
    rw [show PublicTrace.aborted u = false from ok]
    apply ih
    change (hist.2 || PublicTrace.aborted u) = false
    simp [live,ok]

private theorem trial (P : BitProtocol) {n h d w : ℕ} (I : Instrument Unit d) (choice : Bool) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : MatrixGuess.CycleTapes P n C)
    (input : Graph h) {r : ℕ} (ρ : JointOperator d r) :
    (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((logic I choice P n h w).replies G)
      guess C tapes input).branch true ρ = if guess.isNone = choice then I.branch () ρ else 0 := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial
  exact compile_live P I choice G guess C tapes _ _ _ rfl ρ

theorem matched (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    ((native width).matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ =
      (1/2 : ℝ) • (OperationalVerifier.actual A.channel J.d).branch () ρ := by
  let I := OperationalVerifier.actual A.channel J.d
  let R := (logic I A.challenge P J.n J.h (width J.n)).replies J.graph
  let μ := PermutationDecoder.fromBits J.h J.n
  let F := OwfCommit.VerifiedSimulation.Replies.fullFamily R J.graph μ
  let C := OwfCommit.VerifiedSimulation.Replies.cycleFamily R μ
    (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
  have full : F.branch true ρ = if false = A.challenge then I.branch () ρ else 0 :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  have cycle : C.branch true ρ = if true = A.challenge then I.branch () ρ else 0 :=
    OwfCommit.VerifierScopeWitness.mix_constant μ _ true ρ _ fun π =>
      OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => trial ..)
  change (mix (PMF.uniformOfFintype Bool) (fun g => if g then C else F)).branch true ρ = (1/2 : ℝ) • I.branch () ρ
  rw [mix_branch,Fintype.sum_bool]
  cases choice : A.challenge <;> simp [full,cycle,choice,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,one_div]

theorem match_probability (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) {r : ℕ}
    (ρ : JointOperator J.d r) (normalized : ρ.trace = 1) :
    (((native width).matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ).trace.re = 1/2 := by
  have total := (OperationalVerifier.actual A.channel J.d).sum_branch_trace ρ
  rw [Fintype.sum_unique,normalized] at total
  rw [matched,Matrix.trace_smul,total]
  norm_num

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
end OwfCommit.ActiveVerifier
