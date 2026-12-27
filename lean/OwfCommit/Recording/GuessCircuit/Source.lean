import OwfCommit.Recording.GuessCircuit.AtRoot
import OwfCommit.Recording.GuessCircuit.Mask
import OwfCommit.Recording.GuessCircuit.Draw
import OwfCommit.Extraction.ReceiverCoins.Root
import OwfCommit.Extraction.ReceiverCoins.Source
import OwfCommit.Recording.HeavySources.SourceEstimate

/-! Exact pullback of the finite continuation from a source cut, including its fair abort score. -/
namespace OwfCommit.GuessCircuitSource

open ClassicalInteraction Matrix NativeSenderOpening
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open SenderMachine (memory width interpreter)
open SenderCircuitPlan (send send_bounded)
open ContinuationTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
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
open GuessCircuitMask (Mask len)
open GuessCircuitPaths (effect)
open SourceGuessEffect (mixedEffect sourceEffect)
open HeavySourceEstimate.Native (sourceGuessEffect)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : SenderMachine.Program) (n k : ℕ)
    (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (component : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (negate : Bool) (D : Transcript → Message → Body (width A n))
    (t : Transcript) (c : Message)

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₀" => (R₀).protocol (S₀).copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n
local notation "T₀" => Bits ((P₀).receiverCoins n)
local notation "w₀" => SourceCoinsRoot.width I f n normal i
local notation "v₀" => SourceCoinsSource.width I f n normal i
local notation "rootDraw" => SourceCoinsRoot.tape I f n normal i
local notation "sourceDraw" => SourceCoinsSource.tape I f n normal i
local notation "q₀" => GuessCircuitAtRoot.count I f n R₀ i
local notation "a₀" => len I f n normal i + 1
local notation "prefixPlan" => fun r => GuessCircuitMask.path I f A n k R₀ normal i r t c

def tail : Mask → Bits (w₀+1) → Plan Bool (memory A n) k
  | none => fun z => constant (z 0)
  | some (u,m,d) => GuessCircuitAtRoot.plan I f A n k R₀ negate i D u m d rootDraw

def fixed (r : T₀) (z : Bits (w₀+1)) : Plan Bool (memory A n) k :=
  bind ((prefixPlan) r) (a₀) (fun a => tail I f A n k normal i negate D a z)

def count := (a₀) + q₀

def plan : Bits (v₀+(w₀+1)) → Plan Bool (memory A n) k :=
  GuessCircuitDraw.combine fun z => fixed I f A n k normal i negate D t c ((sourceDraw) z)

structure Valid : Prop where
  budget : A.gates.fuel n ≤ k
  good : ∀ r u m d, Lands ((prefixPlan) r) (a₀) (some (u,m,d)) →
    ∀ z, Safe S₀ R₀ A n k component i D ((rootDraw) z) u m d

variable (safe : Valid I f A n k normal component i D t c)

include safe in
theorem bounded (z : Bits (v₀+(w₀+1))) :
    Bounded (plan I f A n k normal i negate D t c z) (count I f n normal i) := by
  unfold plan GuessCircuitDraw.combine fixed count
  dsimp only
  apply GuessCircuitDomain.bound _
    (GuessCircuitMask.bounded I f A n k R₀ normal i _ t c safe.budget)
  rintro (_ | ⟨u,m,d⟩) h
  · exact bounded_constant (q₀) _
  · exact GuessCircuitAtRoot.bounded I f A n k R₀ negate component i D u m d rootDraw
      (safe.good _ _ _ _ h) _

include safe in
theorem atTape (r : T₀) :
    effect (fixed I f A n k normal i negate D t c r) (count I f n normal i) =
      sourceEffect (C := C₀) I f n R₀ normal i negate component r t c := by
  rw [← GuessCircuitMask.legal I f A n k R₀ normal i negate component r t c safe.budget]
  rw [show fixed I f A n k normal i negate D t c r =
    fun z => bind ((prefixPlan) r) (a₀) (fun a => tail I f A n k normal i negate D a z) by rfl,
    count,GuessCircuitDomain.average]
  apply GuessCircuitDomain.agree
  intro h l
  have H : Lands ((prefixPlan) r) (a₀) (((prefixPlan) r).output ([] ++ h)) := ⟨h,l,rfl⟩
  generalize ((prefixPlan) r).output ([] ++ h) = x at H ⊢
  rcases x with _ | ⟨u,m,d⟩
  · exact GuessCircuitDraw.fair
  · exact GuessCircuitAtRoot.legal I f A n k R₀ negate normal component i D u m d rootDraw
      (safe.good _ _ _ _ H) (SourceCoinsRoot.law I f n normal i)

include safe in
theorem legal :
    effect (plan I f A n k normal i negate D t c) (count I f n normal i) =
      sourceGuessEffect I f C₀ n normal component i negate t c := by
  apply GuessCircuitLinear.close
  rw [plan,GuessCircuitDraw.value]
  simp_rw [atTape I f A n k normal component i negate D t c safe]
  let E := fun r : T₀ => sourceEffect (C := C₀) I f n R₀ normal i negate component r t c
  rw [GuessCircuitMix.uniform (sourceDraw) E,SourceCoinsSource.law]
  rfl

end
end OwfCommit.GuessCircuitSource
