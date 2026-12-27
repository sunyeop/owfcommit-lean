import OwfCommit.Recording.GuessCircuit.Mask
import OwfCommit.Recording.GuessCircuit.Safe

/-! Budget all possible post-mask reports arising from a source continuation. -/
namespace OwfCommit.GuessCircuitEnvelope

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmBit WordAlgorithmSub
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open SenderMachine (Program width)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open ResponseSamplerOption (encode)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (fixed transform)
open WordAlgorithmScan (project wrap)
open WordAlgorithmTrace (record)
open SenderMachine (interpreter memory)
open GuessCircuitPrefix (Place step span)
open SenderCircuitPlan (send)
open private OwfCommit.ContinuationTrial.destination from OwfCommit.Binding.ContinuationTrial
open GateArithmeticPacket (cat)
open GuessCircuitFrame (place placeData format parse unpack report reportData sent)
open WordAlgorithmRelease
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerCompose (thenDo)
open SenderMemoryScript (Row Static first)
open MeasuredProgramLocal (action)
open GuessCircuitBody (Body Built)
open GuessCircuitBranch (bool unit follow verify detect phase either route)
open GuessCircuitBody (test run)
open GuessCircuitRead (result)
open GuessCircuitTerminal (terminal)
open SenderCircuitPlan (prepare read)
open GuessCircuitSize (sizeOfPlace)
open GuessCircuitBody (cost Clean)
open GuessCircuitTerminal (Good)
open WordAlgorithmGrowth
open StackProgramCompose
open GuessCircuitBank (Outputs Bank)
open GuessCircuitRoot (remaining path Safe)
open GuessCircuitSize (sizeOfRecord increment launch many)
open GuessCircuitDomain (Lands)
open GuessCircuitMask (Mask len segment capture)
open SourceGuessEffect (sourceClock maskClock)
open GuessCircuitSafe (cap)
open SenderMachine (observer)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : Program) (n k : ℕ)
    (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "prior" => len I f n normal i
local notation "later" => remaining S₀ R₀ n i
local notation "maxReply" => HonestReplyWidth.bound I.wire d n
local notation "fuel₀" => (observer A).fuel n

def entry (I : Index F) (d : ℕ → ℕ) (A : Program) (n pre post : ℕ) (t : Transcript) (c : Word) :=
  sizeOfPlace (some (t,c)) + pre * increment I d A n +
    (16 + 4 * (observer A).fuel n + 4 * HonestReplyWidth.bound I.wire d n) +
    (observer A).fuel n + post * increment I d A n

variable (t : Transcript) (c : Word)
    (z : Bits ((PublicTheorem.protocol I.wire f).receiverCoins n))

theorem bound {u : Transcript} {m w : Word}
    (H : Lands (GuessCircuitMask.path I f A n k R₀ normal i z t c) (prior + 1)
      (some (u,m,w))) :
    cap I d A n (later) u m w ≤ entry I d A n (prior) (later) t c := by
  obtain ⟨h,_,eq⟩ := H
  let p := segment I f A n k R₀ normal i z t c
  change (capture I f A n k i (p.output (h.take (prior)))).output (h.drop (prior)) =
    some (u,m,w) at eq
  have grow : sizeOfPlace (p.output (h.take (prior))) ≤
      sizeOfPlace (some (t,c)) + (prior) * increment I d A n :=
    many I f A n k z (sourceClock I f n normal i) (some (t,c)) (prior) _
  cases e : p.output (h.take (prior)) with
  | none => rw [e] at eq; contradiction
  | some a =>
    rcases a with ⟨v,b⟩
    rw [e] at eq grow
    rw [GuessCircuitSize.live] at grow
    let j := maskClock I f n i
    change Option.map (fun a : Word × Word => (v,a.1,a.2))
      ((send A n k j v b).output (h.drop (prior))) = some (u,m,w) at eq
    cases r : (send A n k j v b).output (h.drop (prior)) with
    | none => rw [r] at eq; contradiction
    | some a =>
      rcases a with ⟨m',w'⟩
      obtain ⟨M,W⟩ := SenderCircuitPlan.lengths A n k P₀ j v b (h.drop (prior)) r
      rw [r] at eq
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
      rcases eq with ⟨rfl,rfl,rfl⟩
      unfold cap entry
      omega

theorem polynomial {X : Type} {r n pre post : X → ℕ} {u c : X → Word} {t : X → Transcript}
    (C : Code I) (W : WidthCode d)
    (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits pre))
    (L : Computes r u (digits post)) (T : History r u t) (U : Computes r u c) :
    Poly r (fun x => entry I d A (n x) (pre x) (post x) (t x) (c x)) := by
  have P := size input N
  have B := GuessCircuitSpan.replies C W P
  have Q := GuessCircuitSpan.budget C W A P
  have M := P.fuel (observer A)
  have V := ((const _ 2).mul (size input (HonestImplementationBits.len input T))).add (const _ 2)
  have W' := V.add (size input (HonestImplementationBits.len input U))
  have E : Poly r (fun x => sizeOfPlace (some (t x,c x))) := by
    simpa only [GuessCircuitSize.live,sizeOfRecord] using W'
  have extra := ((const _ 16).add ((const _ 4).mul M)).add ((const _ 4).mul B)
  exact (((E.add ((size input J).mul Q)).add extra).add M).add ((size input L).mul Q)

end
end OwfCommit.GuessCircuitEnvelope
