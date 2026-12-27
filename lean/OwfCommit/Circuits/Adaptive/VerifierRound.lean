import OwfCommit.Circuits.Adaptive.VerifierPath
import OwfCommit.Circuits.Participants.VerifierCostRound

/-!
# Adaptive source histories throughout the real graph protocol

At each edge, the source's measured reply is charged before any
observation is discarded. Early failures still pay for the final
terminal call. The protocol and round bounds coincide with those used
for the network verifier, although the intermediate outcomes differ.
-/
namespace OwfCommit.AdaptiveVerifier.Meter

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open MatrixGuess VerifiedSimulation SequentialSoundness
open CircuitContinuation (programs)
open CircuitVerifierCost (Recorded roundCalls calls)
open AdaptiveVerifierQuery (Query)
open AdaptiveVerifier.Family (Within)
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierTree (fullMessage cycleMessage)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation

abbrev Observations (A : Family) (J : Round) (k : ℕ) :=
  PublicTrace (↥(A.verifier.messages J.size)) k

theorem reply (A : Family) (q : Query) :
    A.Within q.round.size 1 (A.verifier.reply q) :=
  Within.post A q (A.verifier.labelReply q)

theorem challenge (A : Family) (q : Query) :
    A.Within q.round.size 1 (A.verifier.challenge q) :=
  Within.post A q (AdaptiveVerifierProgram.challengeBit ∘ (A.verifier.act q).report)

theorem terminal (A : Family) (q : Query) :
    A.Within q.round.size 1 (A.verifier.terminal q) :=
  Within.post A q (fun _ => ())

variable (A : Family) (P : BitProtocol) (J : Round)
  {Ω : Type} [Fintype Ω] {tail : ℕ}

local notation "rawStep" => A.verifier.step J
local notation "replies" => (A.verifier.wire P J).replies J.graph

theorem taped (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool)
    (tape : Bits (P.senderCoins J.n)) (k : ℕ) (current : Transcript)
    (I : Observations A J k → Instrument Ω J.d) (next : ∀ x, A.Within J.size tail (I x)) :
    A.Within J.size (k + tail)
      (OwfCommit.TranscriptInstrument.taped P J.n (rawStep hist edge) bit tape k current I) := by
  induction k generalizing current with
  | zero =>
    rw [Nat.zero_add]
    exact next ()
  | succ k ih =>
    rw [OwfCommit.TranscriptInstrument.taped,show k+1+tail = 1+(k+tail) by omega]
    apply Within.branch (m := k+tail) (reply A
      (request J hist (.reply edge.val current (P.send J.n bit tape current))))
    intro c
    cases c with
    | none => exact (next _).mono (Nat.le_add_left ..)
    | some a => exact ih _ _ (fun _ => next _)

theorem session (hist : History J.h) (edge : Fin (entries J.h)) (bit : Bool)
    (tape : Option (Bits (P.senderCoins J.n)))
    (I : Observations A J (P.rounds J.n) → Instrument Ω J.d)
    (next : ∀ x, A.Within J.size tail (I x)) :
    A.Within J.size (P.rounds J.n + tail)
      (OwfCommit.TranscriptInstrument.session P J.n (rawStep hist edge) bit tape I) := by
  have fixed (s : Bits (P.senderCoins J.n)) := taped A P J hist edge bit s _ [] I next
  cases tape with
  | some s => exact fixed s
  | none => exact Within.mix _ fixed

theorem tree (advance : Fin (entries J.h) → Recorded J →
      Observations A J (P.rounds J.n) → Recorded J)
    (retained : Fin (entries J.h) → Option (Bits (P.senderCoins J.n)))
    (bits : Fin (entries J.h) → Bool) (edges : List (Fin (entries J.h))) (hist : Recorded J)
    (I : Recorded J → Instrument Ω J.d) (finish : ∀ h, A.Within J.size tail (I h)) :
    A.Within J.size (edges.length * P.rounds J.n + tail)
      (OwfCommit.TranscriptInstrument.tree (P := P) (n := J.n)
        (fun i h => rawStep h.1 i) advance retained bits edges hist I) := by
  induction edges generalizing hist with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact finish hist
  | cons edge rest ih =>
    rw [OwfCommit.TranscriptInstrument.tree,List.length_cons,Nat.succ_mul,
      Nat.add_comm (_ * _),Nat.add_assoc]
    apply session A P J hist.1 edge
    intro x
    dsimp only
    split
    · exact (finish _).mono (Nat.le_add_left ..)
    · exact ih _

theorem close (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Recorded J) :
    A.Within J.size 2
      (OwfCommit.VerifiedSimulation.Replies.measuredReply replies guess C tapes hist) := by
  have abort : A.Within J.size 1 ((replies).abortView hist.1) :=
    terminal A (request J hist.1 .abort)
  have challenge : A.Within J.size 1 ((A.verifier.wire P J).pre.challenge hist.1) :=
    challenge A (request J hist.1 .challenge)
  have full (π : Relabeling J.h) : A.Within J.size 1 ((replies).full π C tapes hist.1) :=
    terminal A (request J hist.1 (.deliver (fullMessage P J π C tapes hist.1)))
  have cycle : A.Within J.size 1 ((replies).cycle C tapes hist.1) :=
    terminal A (request J hist.1 (.deliver (cycleMessage P J C tapes hist.1)))
  unfold OwfCommit.VerifiedSimulation.Replies.measuredReply
  dsimp only
  split
  · cases guess <;> exact (Within.mark _ abort).mono (by decide)
  · apply Within.branch (m := 1) challenge
    intro c
    cases c with
    | none => cases guess <;> exact Within.mark _ abort
    | some b =>
      cases guess with
      | none =>
        cases b
        · exact Within.mark _ (Within.reset A J)
        · exact Within.mark _ cycle
      | some π =>
        cases b
        · exact Within.mark _ (full π)
        · exact Within.mark _ (Within.reset A J)

theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (g : Graph J.h) :
    A.Within J.size (roundCalls P J.n J.h)
      (OwfCommit.VerifiedSimulation.Replies.measuredTrial replies guess C tapes g) := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  refine (tree A P J _ _ _ _ (History.start J.h,false) _ (close A P J guess C tapes)).mono ?_
  simp [roundCalls]

theorem permutation (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    A.Within J.size (roundCalls P J.n J.h)
      (OwfCommit.VerifiedSimulation.Replies.permutationBranches replies J.graph C π b) := by
  cases b <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle] <;>
    apply Within.mix <;> intro t <;> exact trial A P J _ _ _ _

theorem sampled (C : Cycle J.h) (good : IsCycle C) (inside : Contains J.graph C) :
    A.Within J.size (roundCalls P J.n J.h)
      ((replies).sampledHonestInstrument J.graph C good inside) := by
  unfold Replies.sampledHonestInstrument
  apply Within.mix
  intro π
  unfold Replies.honestAtPermutation
  exact Within.collect (permutation A P J C π)

theorem round (n h : ℕ) (g : Graph h) (C : Cycle h) (d : ℕ) (i : Fin (logSquaredRounds n)) :
    A.Within (SimulatorCost.size n h d) (roundCalls P n h)
      (SampledHonest.realRound programs A.verifier P n h g C d i) := by
  unfold SampledHonest.realRound
  split
  · rename_i valid
    exact sampled A P ⟨n,h,g,d,i⟩ C valid.1 valid.2
  · exact (Within.identity A _ d).mono (Nat.zero_le _)

theorem graph (n h : ℕ) (g : Graph h) (C : Cycle h) (d : ℕ) :
    A.Within (SimulatorCost.size n h d) (calls P n h)
      (SequentialVerifier.sequence
        (List.ofFn (SampledHonest.realRound programs A.verifier P n h g C d))) := by
  refine (Within.sequence _ (k := roundCalls P n h) ?_).mono ?_
  · intro I hI
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hI
    exact round A P n h g C d i
  · simp [calls]

end
end OwfCommit.AdaptiveVerifier.Meter
