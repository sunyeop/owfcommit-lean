import OwfCommit.Circuits.Transcript.ActionClose

/-!
# An honest sampled interaction executed by the enlarged verifier

The extra register belongs to the new verifier throughout the entire
round. The old observer performs only the delayed terminal write.
Equality is on each classical input label, with arbitrary joint operators
on the original private memory and reference.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction MatrixGuess InstrumentComposition MatrixSessionHybrid
open GuessCircuitCost (Round)
open FrontierCircuit (Device)
open AdaptiveVerifierProgram (History)
open TranscriptBridge.Terminal (Agrees Write delayed play mix_eq)
open TranscriptBridge.Terminal.Reach (budget)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard empty)
open TranscriptBuffer HamiltonianProtocol VerifiedSimulation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 3200

open private OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.permutationBranches
  OwfCommit.VerifiedSimulation.Replies.restrict from OwfCommit.Simulation.VerifiedSimulation

namespace Records

variable {A B : Device} {J : Round} {k U L : ℕ} {w : Write (2^k)} {P : BitProtocol}
  (H : Records A B J k w L) (E : Protocol P) (guard : Guard P J.n U)
  (le : budget (A.denote.retime J.size) J E U ≤ L)
  (a : Fin (2^k))

local notation "A₀" => A.denote.retime J.size
local notation "left" => (delayed A₀ J P w).replies J.graph
local notation "right" => (B.denote.verifier P (wider k J)).replies J.graph

include H guard le

theorem trial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.measuredTrial left guess C tapes G)
      (OwfCommit.VerifiedSimulation.Replies.measuredTrial right guess C tapes G)
      true a a := by
  have saved : Edge.Saved A₀ J P U (History.start J.h) :=
    ⟨fun _ => empty,by simp [History.start]⟩
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact tree H E guard le _ _ _ (History.start J.h,false) saved _ _ true a
    (close H E le a guess C tapes)

theorem parts (C : Cycle J.h) (π : Relabeling J.h) (b : Bool) :
    Agrees (OwfCommit.VerifiedSimulation.Replies.permutationBranches left J.graph C π b)
      (OwfCommit.VerifiedSimulation.Replies.permutationBranches right J.graph C π b)
      true a a := by
  let T := PMF.uniformOfFintype (TapeVector P J.n J.h)
  cases b
  · exact mix_eq T (fun t => trial H E guard le a (some π) Finset.univ
      (OwfCommit.VerifiedSimulation.Replies.restrict Finset.univ t) (relabelGraph π J.graph))
  · exact mix_eq T (fun t => trial H E guard le a none (relabelCycle π C)
      (OwfCommit.VerifiedSimulation.Replies.restrict (relabelCycle π C) t)
      (relabelGraph π J.graph))

theorem atPermutation (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C)
    (π : Relabeling J.h) :
    Agrees ((left).honestAtPermutation J.graph C valid inside π)
      ((right).honestAtPermutation J.graph C valid inside π) () a a := by
  intro r ρ
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch]
  exact Finset.sum_congr rfl fun b _ => parts H E guard le a C π b r ρ

theorem sampled (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Agrees ((left).sampledHonestInstrument J.graph C valid inside)
      ((right).sampledHonestInstrument J.graph C valid inside) () a a :=
  mix_eq (PermutationDecoder.fromBits J.h J.n) (atPermutation H E guard le a C valid inside)

end Records

theorem logged_round (A B : Device) (P : BitProtocol) (J : Round)
    (k : ℕ) (w : Write (2^k)) (E : Protocol P) (U L : ℕ) (guard : Guard P J.n U)
    (le : budget (A.denote.retime J.size) J E U ≤ L) (H : Records A B J k w L)
    (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) (a : Fin (2^k)) :
    Agrees (play (Device.presentation A) P w J.n J.h J.graph C J.d valid inside J.i)
      (SampledHonest.realRound Device.programs B P J.n J.h J.graph C (J.d*2^k) J.i)
      () a a := by
  unfold SampledHonest.realRound
  rw [dite_eq_left ⟨valid,inside⟩]
  exact Records.sampled H E guard le a C valid inside

end
end OwfCommit.TranscriptCircuit
