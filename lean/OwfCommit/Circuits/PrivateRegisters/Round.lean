import OwfCommit.Circuits.PrivateRegisters.RoundTrace

/-!
# Disabled actions in one measured round

Either a commitment has stopped, or a challenge is requested and the
answer is absent. The latter case writes a missing challenge before
the abort. All sender and permutation mixtures are retained.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction InstrumentComposition GuessCircuitCost HamiltonianProtocol
open MatrixGuess VerifiedSimulation SequentialSoundness
open CircuitModel (Interface)
open TranscriptBridge (Update watch)
open CircuitAlphabet (Context)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
set_option maxRecDepth 2900

open private OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.measuredTrial
  OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation

variable {d e r t m n h : ℕ} {a b : Fin d × Fin r} {x y : Fin e × Fin t}
  {σ : JointOperator (d*m) r} {τ : JointOperator (e*m) t}
  {A B : Interface} (hd : Stops A d) (he : Stops B e)
  (δ : Update m) (P : BitProtocol) (G : Graph h) (i : Fin (logSquaredRounds n))

local notation "J" => (⟨n,h,G,d,i⟩ : Round)
local notation "L" => (⟨n,h,G,e,i⟩ : Round)
local notation "left" => (watch δ (A.verifier P J)).replies G
local notation "right" => (watch δ (B.verifier P L)).replies G

include hd he

private theorem close (guess : Option (Relabeling h)) (C : Cycle h)
    (tapes : CycleTapes P n C) (H : Context J) (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      ((OwfCommit.VerifiedSimulation.Replies.measuredReply left guess C tapes H).branch true σ)
      ((OwfCommit.VerifiedSimulation.Replies.measuredReply right guess C tapes H).branch true τ) := by
  have abortA (ρ : JointOperator (d*m) r) :
      ((left).abortView H.1).branch () ρ = update (δ .abort) ρ :=
    Stops.abort J δ hd H.1 ρ
  have abortB (ρ : JointOperator (e*m) t) :
      ((right).abortView H.1).branch () ρ = update (δ .abort) ρ :=
    Stops.abort L δ he H.1 ρ
  have ca (K : Option Bool → Instrument Bool (d*m)) :
      (thenBranch ((watch δ (A.verifier P J)).pre.challenge H.1) K).branch true σ =
        (K none).branch true (update (δ (.challenge none)) σ) :=
    Stops.challenge J δ hd H.1 K true σ
  have cb (K : Option Bool → Instrument Bool (e*m)) :
      (thenBranch ((watch δ (B.verifier P L)).pre.challenge H.1) K).branch true τ =
        (K none).branch true (update (δ (.challenge none)) τ) :=
    Stops.challenge L δ he H.1 K true τ
  simp only [OwfCommit.VerifiedSimulation.Replies.measuredReply]
  split
  · cases guess
    · simp only [mark_branch,Bool.true_eq_false,ite_false]
      exact SameBlock.zero
    · simp only [mark_branch,ite_true,abortA,abortB]
      exact same.updated _
  · rw [ca,cb]
    cases guess
    · simp only [mark_branch,Bool.true_eq_false,ite_false]
      exact SameBlock.zero
    · simp only [mark_branch,ite_true,abortA,abortB]
      exact (same.updated _).updated _

private theorem trial (guess : Option (Relabeling h)) (C : Cycle h)
    (tapes : CycleTapes P n C) (g : Graph h) (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      ((OwfCommit.VerifiedSimulation.Replies.measuredTrial left guess C tapes g).branch true σ)
      ((OwfCommit.VerifiedSimulation.Replies.measuredTrial right guess C tapes g).branch true τ) := by
  unfold OwfCommit.VerifiedSimulation.Replies.measuredTrial TranscriptInstrument.compile
  exact tree hd he δ P G i _ _ _ _ _ _ true same
    (fun H _ _ ok => close hd he δ P G i guess C tapes H ok)

private theorem permutation (C : Cycle h) (π : Relabeling h) (v : Bool)
    (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      ((OwfCommit.VerifiedSimulation.Replies.permutationBranches left G C π v).branch true σ)
      ((OwfCommit.VerifiedSimulation.Replies.permutationBranches right G C π v).branch true τ) := by
  cases v <;> simp only [OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    Bool.false_eq_true,ite_false,ite_true,OwfCommit.VerifiedSimulation.Replies.measuredFull,
    OwfCommit.VerifiedSimulation.Replies.measuredCycle] <;>
    apply SameBlock.mix <;> intro _ <;> exact trial hd he δ P G i _ _ _ _ same

theorem sampled (C : Cycle h) (valid : IsCycle C) (inside : Contains G C)
    (same : SameBlock a b x y σ τ) :
    SameBlock a b x y
      (((left).sampledHonestInstrument G C valid inside).branch () σ)
      (((right).sampledHonestInstrument G C valid inside).branch () τ) := by
  unfold Replies.sampledHonestInstrument
  apply SameBlock.mix
  intro π
  simp only [Replies.honestAtPermutation,InstrumentCollection.collect_branch]
  exact SameBlock.sum fun v => permutation hd he δ P G i C π v same

end
end OwfCommit.PrivateDimension
