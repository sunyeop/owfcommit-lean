import V19GuessProofMask
import V19GuessProofSafe

/-! Budget all possible post-mask reports arising from a source continuation. -/
namespace OwfCommit.V19GuessProofEnvelope

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (fixed transform)
open V19RoutineProofScan (project wrap)
open V19RoutineProofTrace (record)
open V19UniformSender (interpreter memory)
open V19GuessProofPrefix (Place step span)
open V19SendProofPlan (send)
open private OwfCommit.V19NativeTrial.destination from V19NativeTrial
open V19CircuitProofPacket (cat)
open V19GuessProofFrame (place placeData format parse unpack report reportData sent)
open V19RoutineProofRelease
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo)
open V19EndProofScript (Row Static first)
open V19FlowProofLocal (action)
open V19GuessProofBody (Body Built)
open V19GuessProofBranch (bool unit follow verify detect phase either route)
open V19GuessProofBody (test run)
open V19GuessProofRead (result)
open V19GuessProofTerminal (terminal)
open V19SendProofPlan (prepare read)
open V19GuessProofSize (sizeOfPlace)
open V19GuessProofBody (cost Clean)
open V19GuessProofTerminal (Good)
open V19RoutineProofGrowth
open V19StackProofCompose
open V19GuessProofBank (Outputs Bank)
open V19GuessProofRoot (remaining path Safe)
open V19GuessProofSize (sizeOfRecord increment launch many)
open V19GuessProofDomain (Lands)
open V19GuessProofMask (Mask len segment capture)
open V19SourceGuessEffect (sourceClock maskClock)
open V19GuessProofSafe (cap)
open V19UniformSender (observer)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (A : Program) (n k : ℕ)
    (normal : (V19Grid.schedule I.wire f).normal n = true)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n))

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "prior" => len I f n normal i
local notation "later" => remaining S₀ R₀ n i
local notation "maxReply" => V19HonestReplyWidth.bound I.wire d n
local notation "fuel₀" => (observer A).fuel n

def entry (I : Index F) (d : ℕ → ℕ) (A : Program) (n pre post : ℕ) (t : Transcript) (c : Word) :=
  sizeOfPlace (some (t,c)) + pre * increment I d A n +
    (16 + 4 * (observer A).fuel n + 4 * V19HonestReplyWidth.bound I.wire d n) +
    (observer A).fuel n + post * increment I d A n

variable (t : Transcript) (c : Word)
    (z : Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins n))

theorem bound {u : Transcript} {m w : Word}
    (H : Lands (V19GuessProofMask.path I f A n k R₀ normal i z t c) (prior + 1)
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
    rw [V19GuessProofSize.live] at grow
    let j := maskClock I f n i
    change Option.map (fun a : Word × Word => (v,a.1,a.2))
      ((send A n k j v b).output (h.drop (prior))) = some (u,m,w) at eq
    cases r : (send A n k j v b).output (h.drop (prior)) with
    | none => rw [r] at eq; contradiction
    | some a =>
      rcases a with ⟨m',w'⟩
      obtain ⟨M,W⟩ := V19SendProofPlan.lengths A n k P₀ j v b (h.drop (prior)) r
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
  have B := V19GuessProofSpan.replies C W P
  have Q := V19GuessProofSpan.budget C W A P
  have M := P.fuel (observer A)
  have V := ((const _ 2).mul (size input (V19HonestProofBits.len input T))).add (const _ 2)
  have W' := V.add (size input (V19HonestProofBits.len input U))
  have E : Poly r (fun x => sizeOfPlace (some (t x,c x))) := by
    simpa only [V19GuessProofSize.live,sizeOfRecord] using W'
  have extra := ((const _ 16).add ((const _ 4).mul M)).add ((const _ 4).mul B)
  exact (((E.add ((size input J).mul Q)).add extra).add M).add ((size input L).mul Q)

end
end OwfCommit.V19GuessProofEnvelope
