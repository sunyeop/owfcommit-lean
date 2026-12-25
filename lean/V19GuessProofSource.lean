import V19GuessProofAtRoot
import V19GuessProofMask
import V19GuessProofDraw
import V19CoinProofRoot
import V19CoinProofSource
import V19HeavySourceEstimate

/-! Exact pullback of the finite continuation from a source cut, including its fair abort score. -/
namespace OwfCommit.V19GuessProofSource

open ClassicalInteraction Matrix NativeSenderOpening
open V19FlowProofPlan (Plan eval Bounded)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open V19UniformSender (memory width interpreter)
open V19SendProofPlan (send send_bounded)
open V19NativeTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CompilerTarget TwoPhaseCommitment
open V19GuessProofBody (Body Clean cost)
open V19GuessProofTerminal (Good terminal)
open V19GuessProofPrefix (Place span)
open V19GuessProofDomain (Lands continueAt)
open V19GuessProofPaths (yes)
open V19GuessEffect (terminalRead acceptanceEffectAtTape)
open private OwfCommit.V19NativeTrial.outcomeEffect from V19NativeTrial
open V19PublicKey
open V19GuessProofRoot (trial remaining Safe)
open V19GuessProofMix (challenge challenge_value)
open V19GuessEffect (FreshCoins receiverTape binaryEffect guessEffect guessEffectAtTape)
open V19GuessProofMask (Mask len)
open V19GuessProofPaths (effect)
open V19SourceGuessEffect (mixedEffect sourceEffect)
open V19HeavySourceEstimate.Native (sourceGuessEffect)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : V19UniformSender.Program) (n k : ℕ)
    (normal : (V19Grid.schedule I.wire f).normal n = true)
    (component : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (negate : Bool) (D : Transcript → Message → Body (width A n))
    (t : Transcript) (c : Message)

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => (R₀).protocol (S₀).copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n
local notation "T₀" => Bits ((P₀).receiverCoins n)
local notation "w₀" => V19CoinProofRoot.width I f n normal i
local notation "v₀" => V19CoinProofSource.width I f n normal i
local notation "rootDraw" => V19CoinProofRoot.tape I f n normal i
local notation "sourceDraw" => V19CoinProofSource.tape I f n normal i
local notation "q₀" => V19GuessProofAtRoot.count I f n R₀ i
local notation "a₀" => len I f n normal i + 1
local notation "prefixPlan" => fun r => V19GuessProofMask.path I f A n k R₀ normal i r t c

def tail : Mask → Bits (w₀+1) → Plan Bool (memory A n) k
  | none => fun z => constant (z 0)
  | some (u,m,d) => V19GuessProofAtRoot.plan I f A n k R₀ negate i D u m d rootDraw

def fixed (r : T₀) (z : Bits (w₀+1)) : Plan Bool (memory A n) k :=
  bind ((prefixPlan) r) (a₀) (fun a => tail I f A n k normal i negate D a z)

def count := (a₀) + q₀

def plan : Bits (v₀+(w₀+1)) → Plan Bool (memory A n) k :=
  V19GuessProofDraw.combine fun z => fixed I f A n k normal i negate D t c ((sourceDraw) z)

structure Valid : Prop where
  budget : A.gates.fuel n ≤ k
  good : ∀ r u m d, Lands ((prefixPlan) r) (a₀) (some (u,m,d)) →
    ∀ z, Safe S₀ R₀ A n k component i D ((rootDraw) z) u m d

variable (safe : Valid I f A n k normal component i D t c)

include safe in
theorem bounded (z : Bits (v₀+(w₀+1))) :
    Bounded (plan I f A n k normal i negate D t c z) (count I f n normal i) := by
  unfold plan V19GuessProofDraw.combine fixed count
  dsimp only
  apply V19GuessProofDomain.bound _
    (V19GuessProofMask.bounded I f A n k R₀ normal i _ t c safe.budget)
  rintro (_ | ⟨u,m,d⟩) h
  · exact bounded_constant (q₀) _
  · exact V19GuessProofAtRoot.bounded I f A n k R₀ negate component i D u m d rootDraw
      (safe.good _ _ _ _ h) _

include safe in
theorem atTape (r : T₀) :
    effect (fixed I f A n k normal i negate D t c r) (count I f n normal i) =
      sourceEffect (C := C₀) I f n R₀ normal i negate component r t c := by
  rw [← V19GuessProofMask.legal I f A n k R₀ normal i negate component r t c safe.budget]
  rw [show fixed I f A n k normal i negate D t c r =
    fun z => bind ((prefixPlan) r) (a₀) (fun a => tail I f A n k normal i negate D a z) by rfl,
    count,V19GuessProofDomain.average]
  apply V19GuessProofDomain.agree
  intro h l
  have H : Lands ((prefixPlan) r) (a₀) (((prefixPlan) r).output ([] ++ h)) := ⟨h,l,rfl⟩
  generalize ((prefixPlan) r).output ([] ++ h) = x at H ⊢
  rcases x with _ | ⟨u,m,d⟩
  · exact V19GuessProofDraw.fair
  · exact V19GuessProofAtRoot.legal I f A n k R₀ negate normal component i D u m d rootDraw
      (safe.good _ _ _ _ H) (V19CoinProofRoot.law I f n normal i)

include safe in
theorem legal :
    effect (plan I f A n k normal i negate D t c) (count I f n normal i) =
      sourceGuessEffect I f C₀ n normal component i negate t c := by
  apply V19GuessProofLinear.close
  rw [plan,V19GuessProofDraw.value]
  simp_rw [atTape I f A n k normal component i negate D t c safe]
  let E := fun r : T₀ => sourceEffect (C := C₀) I f n R₀ normal i negate component r t c
  rw [V19GuessProofMix.uniform (sourceDraw) E,V19CoinProofSource.law]
  rfl

end
end OwfCommit.V19GuessProofSource
