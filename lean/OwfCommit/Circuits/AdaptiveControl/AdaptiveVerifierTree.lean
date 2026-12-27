import OwfCommit.Circuits.AdaptiveControl.AdaptiveFairDraw

/-! The physical matched round is a tree of true verifier calls and fair
coin draws. The saved transcripts select the subsequent gate queries and
the prover response. Each private environment outcome remains a fine path. -/
namespace OwfCommit.AdaptiveVerifierTree

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open Matrix MatrixGuess VerifiedSimulation AdaptivePath AdaptiveVerifierProgram
open scoped BigOperators Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.HonestChallenge.Strategy.update from OwfCommit.Arguments.Graph.HonestChallenge
open private OwfCommit.VerifiedSimulation.Replies.measuredReply OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.fullFamily OwfCommit.VerifiedSimulation.Replies.cycleFamily
  OwfCommit.VerifiedSimulation.Replies.failure OwfCommit.VerifiedSimulation.Replies.restrict from OwfCommit.Simulation.VerifiedSimulation

abbrev Context (J : Round) := History J.h × Bool

def taped {Ω : Type} (A : Program) (P : BitProtocol) (J : Round) (hist : History J.h)
    (edge : Fin (entries J.h)) (bit : Bool) (tape : Bits (P.senderCoins J.n)) :
    (k : ℕ) → Transcript → (PublicTrace (↥(alphabet A J.n)) k → Tree Ω J.d) → Tree Ω J.d
  | 0, _, next => next ()
  | k+1, current, next =>
    let m := P.send J.n bit tape current
    (replyCall A (request J hist (.reply edge.val current m))).bind fun answer =>
      match answer with
      | none => next (m,none)
      | some r => taped A P J hist edge bit tape k (current ++ [(m,r.val)])
          (fun tail => next (m,some (r,tail)))

theorem taped_correct {Ω : Type} [Fintype Ω] {r : ℕ} (A : Program) (P : BitProtocol) (J : Round)
    (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool) (tape : Bits (P.senderCoins J.n))
    (k : ℕ) (current : Transcript) (next : PublicTrace (↥(alphabet A J.n)) k → Tree Ω J.d)
    (I : PublicTrace (↥(alphabet A J.n)) k → Instrument Ω J.d) (z : Ω) (ρ : JointOperator J.d r)
    (agree : ∀ trace (σ : JointOperator J.d r), (next trace).apply z σ = (I trace).branch z σ) :
    (taped A P J hist edge bit tape k current next).apply z ρ =
      (OwfCommit.TranscriptInstrument.taped P J.n (edgeStep A J hist edge) bit tape k current I).branch z ρ := by
  induction k generalizing current ρ with
  | zero => exact agree () ρ
  | succ k ih =>
    rw [taped,OwfCommit.TranscriptInstrument.taped]
    apply bind_correct
    · intro x
      exact replyCall_apply ..
    · intro answer σ
      cases answer with
      | none => exact agree _ _
      | some u => exact ih _ _ _ σ (fun trace => agree _)

def session {Ω : Type} (A : Program) (P : BitProtocol) (J : Round) (hist : History J.h)
    (edge : Fin (entries J.h)) (bit : Bool) (tape : Option (Bits (P.senderCoins J.n)))
    (next : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n) → Tree Ω J.d) : Tree Ω J.d :=
  match tape with
  | some s => taped A P J hist edge bit s (P.rounds J.n) [] next
  | none => (AdaptiveFairDraw.bits J.d (P.senderCoins J.n)).bind fun s =>
      taped A P J hist edge bit s (P.rounds J.n) [] next

theorem session_correct {Ω : Type} [Fintype Ω] {r : ℕ} (A : Program) (P : BitProtocol) (J : Round)
    (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool) (tape : Option (Bits (P.senderCoins J.n)))
    (next : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n) → Tree Ω J.d)
    (I : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n) → Instrument Ω J.d) (z : Ω) (ρ : JointOperator J.d r)
    (agree : ∀ trace (σ : JointOperator J.d r), (next trace).apply z σ = (I trace).branch z σ) :
    (session A P J hist edge bit tape next).apply z ρ =
      (OwfCommit.TranscriptInstrument.session P J.n (edgeStep A J hist edge) bit tape I).branch z ρ := by
  cases tape with
  | some s => exact taped_correct A P J hist edge bit s _ [] next I z ρ agree
  | none =>
    exact AdaptiveFairDraw.follows_correct (AdaptiveFairDraw.bits_law J.d (P.senderCoins J.n))
      _ _ z ρ (fun s σ => taped_correct A P J hist edge bit s _ [] next I z σ agree)

def advance (A : Program) (P : BitProtocol) (J : Round) (edge : Fin (entries J.h)) (hist : Context J)
    (trace : PublicTrace (↥(alphabet A J.n)) (P.rounds J.n)) : Context J :=
  OwfCommit.HonestChallenge.Strategy.update (wire A P J).pre edge hist trace

def protocol {Ω : Type} (A : Program) (P : BitProtocol) (J : Round)
    (bits : Fin (entries J.h) → Bool) (retained : Fin (entries J.h) → Option (Bits (P.senderCoins J.n))) :
    List (Fin (entries J.h)) → Context J → (Context J → Tree Ω J.d) → Tree Ω J.d
  | [], hist, finish => finish hist
  | edge::rest, hist, finish => session A P J hist.1 edge (bits edge) (retained edge) fun trace =>
    let after := advance A P J edge hist trace
    if MatrixSessionHybrid.PublicTrace.aborted trace then finish after
    else protocol A P J bits retained rest after finish

theorem protocol_correct {Ω : Type} [Fintype Ω] {r : ℕ} (A : Program) (P : BitProtocol) (J : Round)
    (bits : Fin (entries J.h) → Bool) (retained : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (edges : List (Fin (entries J.h))) (hist : Context J) (finish : Context J → Tree Ω J.d)
    (F : Context J → Instrument Ω J.d) (z : Ω) (ρ : JointOperator J.d r)
    (agree : ∀ h (σ : JointOperator J.d r), (finish h).apply z σ = (F h).branch z σ) :
    (protocol A P J bits retained edges hist finish).apply z ρ =
      (OwfCommit.TranscriptInstrument.tree (fun i h => edgeStep A J h.1 i) (advance A P J)
        retained bits edges hist F).branch z ρ := by
  induction edges generalizing hist ρ with
  | nil => exact agree _ _
  | cons edge tail ih =>
    rw [protocol,OwfCommit.TranscriptInstrument.tree]
    apply session_correct A P J hist.1 edge
    intro trace σ
    dsimp only
    split
    · exact agree _ _
    · exact ih _ _

def marked {Ω : Type} {d : ℕ} (T : Tree Unit d) (o : Ω) : Tree Ω d := T.bind fun _ => .leaf o

theorem marked_correct {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d r : ℕ}
    (T : Tree Unit d) (I : Instrument Unit d) (o z : Ω) (ρ : JointOperator d r)
    (same : T.apply () ρ = I.branch () ρ) : (marked T o).apply z ρ = (mark o I).branch z ρ := by
  rw [marked,Tree.bind_apply,Fintype.sum_unique,Tree.apply,mark_branch,same]
  by_cases selected : o = z <;> simp [selected,eq_comm]

def failureCall (d : ℕ) : Tree Unit d :=
  .step (fun j : Fin d => Matrix.single (⟨0,Nat.zero_lt_of_lt j.isLt⟩ : Fin d) j 1) fun _ => .leaf ()

theorem failureCall_apply (d : ℕ) {r : ℕ} (ρ : JointOperator d r) :
    (failureCall d).apply () ρ = (OwfCommit.VerifiedSimulation.Replies.failure d).branch () ρ := by
  simp only [failureCall,Tree.apply,ite_true]
  rfl

def cycleMessage (P : BitProtocol) (J : Round) (C : Cycle J.h) (tapes : CycleTapes P J.n C)
    (hist : History J.h) : Message :=
  GraphWire.encode (.cycle (cycleAnswer P J.n C tapes hist.commitments))

def fullMessage (P : BitProtocol) (J : Round) (π : Relabeling J.h) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : History J.h) : Message :=
  let allTapes (e : Edge J.h) : Bits (P.senderCoins J.n) := if he : e ∈ C then tapes ⟨e,he⟩ else fun _ => false
  GraphWire.encode (.full (fullAnswer P J.n J.graph π allTapes hist.commitments))

def closeRound (A : Program) (P : BitProtocol) (J : Round) (guess : Option (Relabeling J.h))
    (C : Cycle J.h) (tapes : CycleTapes P J.n C) (hist : Context J) : Tree Bool J.d :=
  let abort := terminalCall A (request J hist.1 .abort)
  if hist.2 then marked abort guess.isSome
  else (challengeCall A (request J hist.1 .challenge)).bind fun b =>
    match guess,b with
    | none,some true => marked (terminalCall A (request J hist.1 (.deliver (cycleMessage P J C tapes hist.1)))) true
    | some π,some false => marked (terminalCall A (request J hist.1 (.deliver (fullMessage P J π C tapes hist.1)))) true
    | _,none => marked abort guess.isSome
    | _,_ => marked (failureCall J.d) false

theorem closeRound_correct (A : Program) (P : BitProtocol) (J : Round) (guess : Option (Relabeling J.h))
    (C : Cycle J.h) (tapes : CycleTapes P J.n C) (hist : Context J) {r : ℕ}
    (z : Bool) (ρ : JointOperator J.d r) : (closeRound A P J guess C tapes hist).apply z ρ =
      (OwfCommit.VerifiedSimulation.Replies.measuredReply ((wire A P J).replies J.graph)
        guess C tapes hist).branch z ρ := by
  simp only [closeRound,OwfCommit.VerifiedSimulation.Replies.measuredReply]
  cases stopped : hist.2
  · simp only [Bool.false_eq_true,ite_false]
    apply bind_correct
    · intro x
      exact challengeCall_apply ..
    · intro b σ
      rcases b with _ | (_ | _) <;> cases guess <;> apply marked_correct <;>
        first | exact terminalCall_apply .. | exact failureCall_apply ..
  · simp only [ite_true]
    cases guess <;> exact marked_correct _ _ _ z ρ (terminalCall_apply ..)

def trial (A : Program) (P : BitProtocol) (J : Round) (guess : Option (Relabeling J.h))
    (C : Cycle J.h) (tapes : CycleTapes P J.n C) (G : Graph J.h) : Tree Bool J.d :=
  let E := (wire A P J).pre.engine guess.isNone
  protocol A P J (fun i => G ((edgeOrder J.h).get i)) (E.plan C tapes).retained
    (List.finRange (entries J.h)) (E.start C tapes) (closeRound A P J guess C tapes)

theorem trial_correct (A : Program) (P : BitProtocol) (J : Round) (guess : Option (Relabeling J.h))
    (C : Cycle J.h) (tapes : CycleTapes P J.n C) (G : Graph J.h) {r : ℕ}
    (z : Bool) (ρ : JointOperator J.d r) : (trial A P J guess C tapes G).apply z ρ =
      (OwfCommit.VerifiedSimulation.Replies.measuredTrial ((wire A P J).replies J.graph)
        guess C tapes G).branch z ρ := by
  unfold trial OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact protocol_correct A P J _ _ _ _ _ _ z ρ (fun hist σ => closeRound_correct A P J guess C tapes hist z σ)

def trialAtPermutation (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) (π : Relabeling J.h) : Tree Bool J.d :=
  (AdaptiveFairDraw.vector P J.n J.h J.d).bind fun tapes =>
    if guess then
      trial A P J none (orderedCycle π) (OwfCommit.VerifiedSimulation.Replies.restrict (orderedCycle π) tapes)
        (fun e => decide (e ∈ orderedCycle π))
    else trial A P J (some π) Finset.univ (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ tapes)
      (relabelGraph π J.graph)

theorem trialAtPermutation_correct (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) (π : Relabeling J.h)
    {r : ℕ} (z : Bool) (ρ : JointOperator J.d r) : (trialAtPermutation A P J guess π).apply z ρ =
      (if guess then OwfCommit.VerifiedSimulation.Replies.measuredCycle ((wire A P J).replies J.graph)
        (fun e => decide (e ∈ orderedCycle π)) (orderedCycle π)
      else OwfCommit.VerifiedSimulation.Replies.measuredFull ((wire A P J).replies J.graph) J.graph π).branch z ρ := by
  cases guess <;> simp only [trialAtPermutation,Bool.false_eq_true,ite_false,ite_true,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle,OwfCommit.VerifiedSimulation.Replies.measuredFull] <;>
    exact AdaptiveFairDraw.follows_correct (AdaptiveFairDraw.vector_law P J.n J.h J.d)
      _ _ z ρ (fun _ σ => trial_correct A P J _ _ _ _ z σ)

def branchTree (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) : Tree Bool J.d :=
  (AdaptiveFairDraw.permutation J.h J.d J.n).bind (trialAtPermutation A P J guess)

theorem branchTree_correct (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) {r : ℕ}
    (z : Bool) (ρ : JointOperator J.d r) : (branchTree A P J guess).apply z ρ =
      (if guess then OwfCommit.VerifiedSimulation.Replies.cycleFamily ((wire A P J).replies J.graph)
        (PermutationDecoder.fromBits J.h J.n) (fun π e => decide (e ∈ orderedCycle π)) orderedCycle
      else OwfCommit.VerifiedSimulation.Replies.fullFamily ((wire A P J).replies J.graph) J.graph
        (PermutationDecoder.fromBits J.h J.n)).branch z ρ := by
  rw [branchTree,Tree.bind_apply]
  have sampled (π : Relabeling J.h) : (AdaptiveFairDraw.permutation J.h J.d J.n).apply π ρ =
      ((PermutationDecoder.fromBits J.h J.n) π).toReal • ρ :=
    AdaptiveFairDraw.permutation_law J.h J.d J.n π ρ
  simp only [sampled,tree_smul,trialAtPermutation_correct]
  cases guess <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    OwfCommit.VerifiedSimulation.Replies.cycleFamily,OwfCommit.VerifiedSimulation.Replies.fullFamily,mix_branch]

/-- The complete matched (or mismatch) execution before amplification. -/
def matchedTree (A : Program) (P : BitProtocol) (J : Round) : Tree Bool J.d :=
  (AdaptiveFairDraw.bit J.d).bind (branchTree A P J)

theorem matchedTree_branch (A : Program) (P : BitProtocol) (J : Round) {r : ℕ}
    (z : Bool) (ρ : JointOperator J.d r) : (matchedTree A P J).apply z ρ =
      (native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch z ρ := by
  unfold matchedTree NativePrograms.matchedInstrument Replies.samplerInstrument
  exact AdaptiveFairDraw.follows_correct (AdaptiveFairDraw.bit_law J.d) _ _ z ρ
    (fun g σ => branchTree_correct A P J g z σ)

end
end OwfCommit.AdaptiveVerifierTree
