import OwfCommit.Transcripts.Simulation.Paths
import OwfCommit.Transcripts.Simulation.Rounds

/-!
# The finite event expansion of the measured interaction

The terminal continuation is reached through the same adaptive transcript
tree as in the graph protocol. Only public communication generates events.
The expansion is uniform in the choice of observer.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction InstrumentComposition Matrix MatrixSessionHybrid
open HamiltonianProtocol MatrixGuess VerifiedSimulation
open SequentialSoundness SequentialVerifier
noncomputable section
set_option maxHeartbeats 170000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace Paths
variable {P : BitProtocol} {n h d : ℕ} {Ω : Type} [Fintype Ω]

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument

private def tapedPaths (i : ℕ) (S : Step d) (b : Bool) (s : Bits (P.senderCoins n))
    (k : ℕ) (t : Transcript) (K : PublicTrace (↥S.messages) k → Family Ω d)
    (z : Ω) (next : ∀ u, Paths (K u) z) :
    Paths (d := d) (fun m δ => OwfCommit.TranscriptInstrument.taped P n
      (watchStep δ i S) b s k t (fun u => K u m δ)) z := by
  induction k generalizing t with
  | zero => exact next ()
  | succ k ih =>
    let w := P.send n b s t
    let event := fun o : Option (↥S.messages) => Event.exchange i w (o.map Subtype.val)
    let rest : Option (↥S.messages) → Family Ω d := fun o m δ =>
      match o with
      | none => K (w,none) m δ
      | some u => OwfCommit.TranscriptInstrument.taped P n (watchStep δ i S)
          b s k (t ++ [(w,u.val)]) (fun v => K (w,some (u,v)) m δ)
    have eq : (fun m (δ : Update m) => OwfCommit.TranscriptInstrument.taped P n
        (watchStep δ i S) b s (k+1) t (fun u => K u m δ)) =
        (fun m (δ : Update m) => thenBranch
          (monitor (fun o => δ (event o)) (S.instrument t w)) (fun o => rest o m δ)) := by
      funext m δ
      rw [OwfCommit.TranscriptInstrument.taped]
      apply congrArg (thenBranch ((watchStep δ i S).instrument t (P.send n b s t)))
      funext o
      cases o <;> rfl
    rw [eq]
    refine bind (K := rest) (z := z) (fun o => one (S.instrument t w) event o) ?_
    intro o
    cases o with
    | none => exact next (w,none)
    | some u => exact ih (t ++ [(w,u.val)]) (fun v => K (w,some (u,v))) (fun _ => next _)

private def sessionPaths (i : ℕ) (S : Step d) (b : Bool)
    (s : Option (Bits (P.senderCoins n)))
    (K : PublicTrace (↥S.messages) (P.rounds n) → Family Ω d) (z : Ω)
    (next : ∀ u, Paths (K u) z) :
    Paths (d := d) (fun m δ => OwfCommit.TranscriptInstrument.session P n
      (watchStep δ i S) b s (fun u => K u m δ)) z := by
  cases s with
  | some s => exact tapedPaths i S b s _ [] K z next
  | none =>
    exact mix (PMF.uniformOfFintype (Bits (P.senderCoins n)))
      (fun s => tapedPaths i S b s _ [] K z next)

private def treePaths {H : Type} (step : Fin (entries h) → H → Step d)
    (advance : (i : Fin (entries h)) → (t : H) →
      PublicTrace (↥(step i t).messages) (P.rounds n) → H)
    (s : Fin (entries h) → Option (Bits (P.senderCoins n))) (b : Fin (entries h) → Bool)
    (ls : List (Fin (entries h))) (t : H) (K : H → Family Ω d) (z : Ω)
    (next : ∀ u, Paths (K u) z) :
    Paths (d := d) (fun m δ => OwfCommit.TranscriptInstrument.tree (P := P) (n := n)
      (fun i t => watchStep δ i.val (step i t)) advance s b ls t (fun u => K u m δ)) z := by
  induction ls generalizing t with
  | nil => exact next t
  | cons i ls ih =>
    let rest : PublicTrace (↥(step i t).messages) (P.rounds n) → Family Ω d :=
      fun u m δ =>
        if MatrixSessionHybrid.PublicTrace.aborted u then K (advance i t u) m δ
        else OwfCommit.TranscriptInstrument.tree (P := P) (n := n)
          (fun j v => watchStep δ j.val (step j v)) advance s b ls
          (advance i t u) (fun v => K v m δ)
    refine sessionPaths (P := P) (n := n) i.val (step i t) (b i) (s i) rest z ?_
    intro u
    by_cases hab : MatrixSessionHybrid.PublicTrace.aborted u = true
    · simp only [rest,ite_eq_left hab]
      exact next _
    · simp only [rest,ite_eq_right hab]
      exact ih _

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.permutationBranches
  OwfCommit.VerifiedSimulation.Replies.failure OwfCommit.VerifiedSimulation.Replies.restrict
  from OwfCommit.Simulation.VerifiedSimulation

private def replyPaths (W : WireLogic P n h d) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C) (t : W.pre.Context) :
    Paths (d := d) (fun _ δ =>
      OwfCommit.VerifiedSimulation.Replies.measuredReply
        ((watch δ W).replies G) guess C tapes t) true := by
  let onAbort := one (W.abortView t.1) (fun _ => Event.abort) ()
  let onDelivery (w : Message) := one (W.deliver t.1 w) (fun _ => Event.deliver w) ()
  let cycleMessage := GraphWire.encode (.cycle (cycleAnswer P n C tapes (W.commitments t.1)))
  let fullMessage (π : Relabeling h) :=
    let tape (e : Edge h) : Bits (P.senderCoins n) :=
      if he : e ∈ C then tapes ⟨e,he⟩ else fun _ => false
    GraphWire.encode (.full (fullAnswer P n G π tape (W.commitments t.1)))
  let failed : Family Unit d := fun m _ => OwfCommit.VerifiedSimulation.Replies.failure (d*m)
  cases ha : t.2
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,Bool.false_eq_true,ite_false]
    refine bind (fun o => one (W.pre.challenge t.1) Event.challenge o) ?_
    intro o
    cases guess <;> rcases o with _ | (_ | _)
    · exact miss (fun _ δ => (watch δ W).abortView t.1)
    · exact miss failed
    · exact hit (onDelivery cycleMessage)
    · exact hit onAbort
    · rename_i π
      exact hit (onDelivery (fullMessage π))
    · exact miss failed
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,ite_true]
    cases guess
    · exact miss (fun _ δ => (watch δ W).abortView t.1)
    · exact hit onAbort

private def trialPaths (W : WireLogic P n h d) (G : Graph h)
    (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C) (g : Graph h) :
    Paths (d := d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.measuredTrial
      ((watch δ W).replies G) guess C tapes g) true := by
  let E := W.pre.engine guess.isNone
  let Q := E.plan C tapes
  exact treePaths (P := P) (n := n) (h := h) Q.step Q.advance Q.retained
    (fun i => g ((edgeOrder h).get i)) (List.finRange (entries h)) (E.start C tapes)
    _ true (replyPaths W G guess C tapes)

private def parts (W : WireLogic P n h d) (G : Graph h) (C : Cycle h)
    (π : Relabeling h) (b : Bool) :
    Paths (d := d) (fun _ δ => OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((watch δ W).replies G) G C π b) true := by
  let T := PMF.uniformOfFintype (TapeVector P n h)
  cases b
  · exact mix T (fun t => trialPaths W G (some π) Finset.univ
      (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ t) (relabelGraph π G))
  · exact mix T (fun t => trialPaths W G none (relabelCycle π C)
      (OwfCommit.VerifiedSimulation.Replies.restrict (relabelCycle π C) t) (relabelGraph π G))

private def atPermutation (W : WireLogic P n h d) (G : Graph h) (C : Cycle h)
    (valid : IsCycle C) (contains : Contains G C) (π : Relabeling h) :
    Paths (d := d) (fun _ δ => ((watch δ W).replies G).honestAtPermutation
      G C valid contains π) () := by
  refine collect (parts W G C π) ?_
  intro m δ r σ
  rw [Replies.honestAtPermutation,InstrumentCollection.collect_branch]

private def honest (W : WireLogic P n h d) (G : Graph h) (C : Cycle h)
    (valid : IsCycle C) (contains : Contains G C) :
    Paths (d := d) (fun _ δ => ((watch δ W).replies G).sampledHonestInstrument
      G C valid contains) () :=
  mix (PermutationDecoder.fromBits h n) (atPermutation W G C valid contains)

private def roundPaths (A : NativePrograms) (V : A.Verifier) (P : BitProtocol)
    (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (valid : IsCycle C)
    (contains : Contains G C) (i : Fin (logSquaredRounds n)) :
    Paths (d := d) (fun m δ =>
      SampledHonest.realRound (programs A) (observed A V d δ) P n h G C (d*m) i) () := by
  have eq : (fun m δ =>
      SampledHonest.realRound (programs A) (observed A V d δ) P n h G C (d*m) i) =
      (fun (m : ℕ) (δ : Update m) =>
        ((watch δ (A.round V P n h G d i)).replies G).sampledHonestInstrument G C valid contains) := by
    funext m δ
    unfold SampledHonest.realRound
    rw [dite_eq_left ⟨valid,contains⟩,observed_round]
  rw [eq]
  exact honest (A.round V P n h G d i) G C valid contains

/-- The event expansion of the actual repeated verifier. No bound on the
number of possible private states, and no efficient transcript enumeration,
is used in the proof. -/
def repeated (A : NativePrograms) (V : A.Verifier) (P : BitProtocol)
    (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) (valid : IsCycle C)
    (contains : Contains G C) :
    Paths (d := d) (fun m δ =>
      real (programs A) (observed A V d δ) P n h G C (d*m)) () := by
  simp only [real,List.ofFn_eq_map]
  exact rounds (roundPaths A V P n h G C d valid contains) (List.finRange _)

end Paths
end
end OwfCommit.TranscriptBridge
