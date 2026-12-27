import OwfCommit.Transcripts.Simulation.TerminalOrder
import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTree

/-!
# Late transcript writes from actual terminal packets

At each reply and challenge, leave the observer untouched. Perform the
only classical update at delivery or abort using the bytes of that call.
All probabilities and the verifier's full private and reference state are
preserved on every honest sampled interaction.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierQuery (Phase Query)
open CircuitModel (Interface)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open GuessCircuitCost (Round)
open TranscriptBuffer HamiltonianProtocol VerifiedSimulation
open scoped Classical
noncomputable section
set_option maxHeartbeats 860000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.permutationBranches
  OwfCommit.VerifiedSimulation.Replies.failure OwfCommit.VerifiedSimulation.Replies.restrict
  from OwfCommit.Simulation.VerifiedSimulation

abbrev Write (m : ℕ) := Message → Fin m → Fin m

variable {m d : ℕ} (δ : Update m)

def applyPacket : Write m := fun w a => feed δ a ((raw w).getD [])

theorem write_request (J : Round) (H : History J.h) (ph : Phase) (a : Fin m) :
    applyPacket δ (request J H ph).encode a = feed δ a (events H ph) := by
  simp [applyPacket]

def Handles (w : Write m) : Prop :=
  ∀ q : Query, Final q → ∀ a, w q.encode a = feed δ a (read q)

theorem handles : Handles δ (applyPacket δ) := by
  intro q _ a
  simp [applyPacket]

/-- Instrumented wire operations. Only the two terminal calls consume
a packet. Their input is the verifier's own ordinary request string. -/
def delayed (A : Interface) (J : Round) (P : BitProtocol) (w : Write m) :
    WireLogic P J.n J.h (J.d*m) where
  pre := (watch (silent m) (A.wire P J)).pre
  commitments := History.commitments
  deliver H y := monitor (fun _ => w (request J H (.deliver y)).encode) ((A.wire P J).deliver H y)
  abortView H := monitor (fun _ => w (request J H .abort).encode) ((A.wire P J).abortView H)

private theorem miss (I L : Instrument Unit (d*m)) (a b : Fin m) :
    Agrees (mark false I) (mark false L) true a b := by
  intro r ρ
  simp [mark_branch]

private theorem hit (I : Instrument Unit d) (f g : Fin m → Fin m) (a b : Fin m)
    (eq : f a = g b) :
    Agrees (mark true (monitor (fun _ => f) I)) (mark true (monitor (fun _ => g) I))
      true a b := by
  intro r ρ
  simp only [mark_branch,ite_true,monitor_attach,eq]

variable (w : Write m) (good : Handles δ w)
include good
variable (A : Interface) (J : Round) (P : BitProtocol) (a : Fin m)
local notation "W₀" => A.wire P J
local notation "W₁" => watch δ W₀
local notation "W₂" => delayed A J P w

private theorem deliver_eq (H : History J.h) (c : Bool) (y : Message)
    (safe : Limited J.h H.stopped) (bit : y.head? = some c) :
    Agrees (mark true ((W₁).deliver H y)) (mark true ((W₂).deliver H y)) true
      (δ (.challenge (some c)) (feed δ a (history H))) a := by
  refine hit ((W₀).deliver H y) (δ (.deliver y))
    (w (request J H (.deliver y)).encode) _ _ ?_
  rw [good _ ⟨safe,Or.inr ⟨y,rfl⟩⟩,read_request,events,feed_append,bit]
  rfl

theorem reply (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : Edge.HistoryFlag J)
    (safe : Limited J.h t.1.stopped) (stopped : t.1.stopped.isSome = t.2) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.measuredReply
      ((W₁).replies J.graph) guess C tapes t)
      (OwfCommit.VerifiedSimulation.Replies.measuredReply
      ((W₂).replies J.graph) guess C tapes t) true (feed δ a (history t.1)) a := by
  have close := hit ((W₀).abortView t.1) (δ .abort) (w (request J t.1 .abort).encode)
  cases ha : t.2
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,Bool.false_eq_true,ite_false]
    apply next (I := (W₀).pre.challenge t.1) (f := fun o => δ (.challenge o)) (g := fun _ => id)
    intro o
    cases guess <;> rcases o with _ | (_ | _)
    · exact miss _ _ _ _
    · exact miss _ _ _ _
    · exact deliver_eq δ w good A J P a t.1 true (cycleMessage P J C tapes t.1) safe rfl
    · refine close _ _ ?_
      rw [good _ ⟨safe,Or.inl rfl⟩,read_request,events,feed_append,stopped,ha]
      rfl
    · rename_i π
      exact deliver_eq δ w good A J P a t.1 false (fullMessage P J π C tapes t.1) safe rfl
    · exact miss _ _ _ _
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,ite_true]
    cases guess
    · exact miss _ _ _ _
    · refine close _ _ ?_
      rw [good _ ⟨safe,Or.inl rfl⟩,read_request,events,feed_append,stopped,ha]
      rfl

theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.measuredTrial
      ((W₁).replies J.graph) guess C tapes G)
      (OwfCommit.VerifiedSimulation.Replies.measuredTrial
      ((W₂).replies J.graph) guess C tapes G) true a a := by
  let engine := (W₀).pre.engine guess.isNone
  have t := tree (P := P) δ A J (engine.plan C tapes).retained
    (fun i => G ((edgeOrder J.h).get i)) (List.finRange (entries J.h))
    (History.start J.h) (start J.h) _ _ true a (reply δ w good A J P a guess C tapes)
  rw [history_start] at t
  exact t

private theorem parts (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((W₁).replies J.graph) J.graph C π b)
      (OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((W₂).replies J.graph) J.graph C π b) true a a := by
  let T := PMF.uniformOfFintype (TapeVector P J.n J.h)
  cases b
  · exact mix_eq T (fun t => trial δ w good A J P a (some π) Finset.univ
      (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ t) (relabelGraph π J.graph))
  · exact mix_eq T (fun t => trial δ w good A J P a none (relabelCycle π C)
      (OwfCommit.VerifiedSimulation.Replies.restrict (relabelCycle π C) t)
      (relabelGraph π J.graph))

private theorem atPermutation (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) :
    Agrees (((W₁).replies J.graph).honestAtPermutation J.graph C valid inside π)
      (((W₂).replies J.graph).honestAtPermutation J.graph C valid inside π) () a a := by
  intro r ρ
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch]
  exact Finset.sum_congr rfl fun b _ => parts δ w good A J P a C π b r ρ

/-- Equality on unnormalized operators with arbitrary reference, for
every finite observer, initial log value and valid graph witness. -/
theorem sampled (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Agrees (((W₁).replies J.graph).sampledHonestInstrument J.graph C valid inside)
      (((W₂).replies J.graph).sampledHonestInstrument J.graph C valid inside) () a a :=
  mix_eq (PermutationDecoder.fromBits J.h J.n) (atPermutation δ w good A J P a C valid inside)

end
end OwfCommit.TranscriptBridge.Terminal
