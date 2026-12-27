import OwfCommit.Recording.GuessCircuit.Root
import OwfCommit.Recording.GuessCircuit.Mix

/-! The fresh receiver tape and the independent coherent versus measured challenge yield the exact binary effect. -/
namespace OwfCommit.GuessCircuitAtRoot

open ClassicalInteraction Matrix NativeSenderOpening
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open SenderMachine (memory width interpreter)
open SenderCircuitPlan (send send_bounded)
open ContinuationTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CompilerTarget TwoPhaseCommitment
open GuessCircuitBody (Body Clean cost)
open GuessCircuitTerminal (Good terminal)
open GuessCircuitPrefix (Place span)
open GuessCircuitDomain (Lands continueAt)
open GuessCircuitPaths (yes)
open GuessEffect (terminalRead acceptanceEffectAtTape)
open private OwfCommit.ContinuationTrial.outcomeEffect from OwfCommit.Binding.ContinuationTrial
open PublicHashKey
open GuessCircuitRoot (trial remaining Safe)
open GuessCircuitMix (challenge challenge_value)
open GuessEffect (FreshCoins receiverTape binaryEffect guessEffect guessEffectAtTape)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : SenderMachine.Program) (n k : ℕ) (R : PublicStop.Rule)
    (negate : Bool) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (component : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (D : Transcript → Message → Body (width A n)) (t : Transcript) (m c : Message)

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "P₀" => R.protocol (S₀).copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n
local notation "T₀" => Bits ((P₀).receiverCoins n)

variable {w : ℕ} (tapes : Bits w → Bits ((R.protocol (ProtocolGrid.schedule I.wire f).copies.protocol).receiverCoins n))

def plan : Bits (w+1) → Plan Bool (memory A n) k :=
  challenge fun z => trial S₀ R A n k negate i D (tapes z) t m c

def count := remaining S₀ R n i + 5

variable (safe : ∀ z, Safe (ProtocolGrid.schedule I.wire f) R A n k component i D (tapes z) t m c)

include safe in
theorem bounded (z : Bits (w+1)) :
    Bounded (plan I f A n k R negate i D t m c tapes z) (count I f n R i) :=
  GuessCircuitMix.challenge_bound _ (fun u b =>
    GuessCircuitRoot.bounded S₀ R A n k negate component i D (tapes u) t m c (safe u) b) z

include safe in
theorem legal (law : (PMF.uniformOfFintype (Bits w)).map tapes =
    (PMF.uniformOfFintype (FreshCoins I f n normal i)).map (receiverTape I f n normal i)) :
    GuessCircuitPaths.effect (plan I f A n k R negate i D t m c tapes) (count I f n R i) =
      binaryEffect (C := C₀) I f n R negate normal component i t m c := by
  let E := fun tape : T₀ => guessEffectAtTape (C := C₀) S₀ n R negate normal component i tape t m c
  apply GuessCircuitLinear.close
  rw [plan,count,challenge_value]
  calc
    _ = ((2:ℝ)^w)⁻¹ • ∑ z, E (tapes z) := by
      apply congrArg (fun M : Operator (memory A n) => ((2:ℝ)^w)⁻¹ • M)
      apply Finset.sum_congr rfl
      intro z _
      have h := GuessCircuitRoot.legal S₀ R A n k negate normal component i D (tapes z) t m c (safe z)
      rw [h false,h true]
      rfl
    _ = _ := by
      rw [GuessCircuitMix.uniform tapes E,law,GuessCircuitMix.push]
      rfl

end
end OwfCommit.GuessCircuitAtRoot
