import OwfCommit.Circuits.Transcript.Bank
import OwfCommit.Transcripts.Simulation.TerminalReach

/-!
# A terminal writer need only be correct at the supplied register

The unobserved prefix leaves its input unchanged. Thus equality at that
single value suffices, which permits an XOR writer on a fresh slot. For
long inputs change the writer only outside the covered traffic bound.
-/
namespace OwfCommit.TranscriptCircuit.AtInput
open TranscriptBridge
open TranscriptBridge.Terminal (Write Agrees delayed Limited history events read_request
  Final next mix_eq tree advance history_start applyPacket)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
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


open private OwfCommit.TranscriptBridge.Terminal.miss
  OwfCommit.TranscriptBridge.Terminal.hit from OwfCommit.Transcripts.Simulation.TerminalRound

variable {m : ℕ} (δ : Update m) (w : Write m)
  (A : Interface) (J : Round) (P : BitProtocol) (a : Fin m)

def Handles (δ : Update m) (w : Write m) (a : Fin m) : Prop :=
  ∀ q : Query, Final q → w q.encode a = feed δ a (Terminal.read q)

section
variable (good : Handles δ w a)
include good

local notation "W₀" => A.wire P J
local notation "W₁" => watch δ W₀
local notation "W₂" => delayed A J P w

private theorem deliver_eq (H : History J.h) (c : Bool) (y : Message)
    (safe : Limited J.h H.stopped) (bit : y.head? = some c) :
    Agrees (mark true ((W₁).deliver H y)) (mark true ((W₂).deliver H y)) true
      (δ (.challenge (some c)) (feed δ a (history H))) a := by
  refine OwfCommit.TranscriptBridge.Terminal.hit ((W₀).deliver H y) (δ (.deliver y))
    (w (request J H (.deliver y)).encode) _ _ ?_
  rw [good _ ⟨safe,Or.inr ⟨y,rfl⟩⟩,read_request,events,feed_append,bit]
  rfl

private theorem reply (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (t : Edge.HistoryFlag J)
    (safe : Limited J.h t.1.stopped) (stopped : t.1.stopped.isSome = t.2) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.measuredReply
      ((W₁).replies J.graph) guess C tapes t)
      (OwfCommit.VerifiedSimulation.Replies.measuredReply
      ((W₂).replies J.graph) guess C tapes t) true (feed δ a (history t.1)) a := by
  have close := OwfCommit.TranscriptBridge.Terminal.hit ((W₀).abortView t.1) (δ .abort) (w (request J t.1 .abort).encode)
  cases ha : t.2
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,Bool.false_eq_true,ite_false]
    apply next (I := (W₀).pre.challenge t.1) (f := fun o => δ (.challenge o)) (g := fun _ => id)
    intro o
    cases guess <;> rcases o with _ | (_ | _)
    · exact OwfCommit.TranscriptBridge.Terminal.miss _ _ _ _
    · exact OwfCommit.TranscriptBridge.Terminal.miss _ _ _ _
    · exact deliver_eq δ w A J P a good t.1 true (cycleMessage P J C tapes t.1) safe rfl
    · refine close _ _ ?_
      rw [id_eq,good _ ⟨safe,Or.inl rfl⟩,read_request,events,feed_append,stopped,ha]
      rfl
    · rename_i π
      exact deliver_eq δ w A J P a good t.1 false (fullMessage P J π C tapes t.1) safe rfl
    · exact OwfCommit.TranscriptBridge.Terminal.miss _ _ _ _
  · simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply,ha,ite_true]
    cases guess
    · exact OwfCommit.TranscriptBridge.Terminal.miss _ _ _ _
    · refine close _ _ ?_
      rw [good _ ⟨safe,Or.inl rfl⟩,read_request,events,feed_append,stopped,ha]
      rfl

private theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.measuredTrial
      ((W₁).replies J.graph) guess C tapes G)
      (OwfCommit.VerifiedSimulation.Replies.measuredTrial
      ((W₂).replies J.graph) guess C tapes G) true a a := by
  let engine := (W₀).pre.engine guess.isNone
  have t := tree (P := P) δ A J (engine.plan C tapes).retained
    (fun i => G ((edgeOrder J.h).get i)) (List.finRange (entries J.h))
    (History.start J.h) (Terminal.start J.h) _ _ true a (reply δ w A J P a good guess C tapes)
  rw [history_start] at t
  exact t

private theorem parts (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((W₁).replies J.graph) J.graph C π b)
      (OwfCommit.VerifiedSimulation.Replies.permutationBranches
      ((W₂).replies J.graph) J.graph C π b) true a a := by
  let T := PMF.uniformOfFintype (TapeVector P J.n J.h)
  cases b
  · exact mix_eq T (fun t => trial δ w A J P a good (some π) Finset.univ
      (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ t) (relabelGraph π J.graph))
  · exact mix_eq T (fun t => trial δ w A J P a good none (relabelCycle π C)
      (OwfCommit.VerifiedSimulation.Replies.restrict (relabelCycle π C) t)
      (relabelGraph π J.graph))

private theorem atPermutation (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) :
    Agrees (((W₁).replies J.graph).honestAtPermutation J.graph C valid inside π)
      (((W₂).replies J.graph).honestAtPermutation J.graph C valid inside π) () a a := by
  intro r ρ
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch]
  exact Finset.sum_congr rfl fun b _ => parts δ w A J P a good C π b r ρ

/-- Equality on unnormalized operators with arbitrary reference, for
every finite observer, initial log value and valid graph witness. -/
theorem sampled (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Agrees (((W₁).replies J.graph).sampledHonestInstrument J.graph C valid inside)
      (((W₂).replies J.graph).sampledHonestInstrument J.graph C valid inside) () a a :=
  mix_eq (PermutationDecoder.fromBits J.h J.n) (atPermutation δ w A J P a good C valid inside)

end

/-- Restrict equality to the public packet allowance. A change to the
classical rule on longer inputs leaves the sampled instrument unchanged. -/
theorem covered {P : BitProtocol} (E : Protocol P) {L U : ℕ}
    (guard : Guard P J.n U) (fit : Terminal.Reach.budget A J E U ≤ L)
    (ok : ∀ q : Query, Final q → q.encode.length ≤ L →
      w q.encode a = feed δ a (Terminal.read q))
    (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Agrees (((watch δ (A.wire P J)).replies J.graph).sampledHonestInstrument
      J.graph C valid inside)
      (((delayed A J P w).replies J.graph).sampledHonestInstrument J.graph C valid inside)
      () a a := by
  let u : Write m := fun z => if z.length ≤ L then w z else applyPacket δ z
  have same : ∀ z : Message, z.length ≤ L → u z = w z := fun _ h => ite_eq_left h
  have good : Handles δ u a := by
    intro q final
    by_cases h : q.encode.length ≤ L
    · rw [same _ h,ok q final h]
    · simp [u,h,applyPacket]
  rw [← Terminal.Reach.sampled_eq A J E L U fit same guard C valid inside]
  exact sampled δ u A J P a good C valid inside

end
end OwfCommit.TranscriptCircuit.AtInput
