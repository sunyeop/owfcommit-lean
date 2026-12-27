import OwfCommit.Recording.GuessCircuit.Bank
import OwfCommit.Recording.GuessCircuit.Span

/-! Explicit root-path budget and its stability on all reachable transcript frames. -/
namespace OwfCommit.GuessCircuitSafe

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

variable {X : Type} {r n k l : X → ℕ} {u m c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (A : Program) {D : Outputs A n}
    {b : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {z : ∀ x, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))}

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f

theorem pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {q : Y → X}
    (H : Bank I f A n b r u l k D) (P : Access r u s v q) :
    Bank I f A (fun y => n (q y)) (fun y => b (q y)) s v
      (fun y => l (q y)) (fun y => k (q y)) (fun y => D (q y)) where
  width := P.get H.width
  room y := H.room (q y)
  good y := H.good (q y)
  codes a t c G := H.codes (fun z => q (a z)) t c (P.trans G)

def cap (I : Index F) (d : ℕ → ℕ) (A : Program) (n j : ℕ) (t : Transcript) (m c : Word) :=
  sizeOfRecord t + (16 + 4*m.length + 4*HonestReplyWidth.bound I.wire d n) +
    c.length + j * increment I d A n

theorem polynomial {j : X → ℕ} (C : Code I) (W : WidthCode d)
    (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits j))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c) :
    Poly r (fun x => cap I d A (n x) (j x) (t x) (m x) (c x)) := by
  have P := size input N
  have L := GuessCircuitSpan.replies C W P
  have Q := GuessCircuitSpan.budget C W A P
  have V := ((const _ 2).mul (size input (HonestImplementationBits.len input T))).add (const _ 2)
  have M' := ((const _ 16).add ((const _ 4).mul
    (size input (HonestImplementationBits.len input M)))).add ((const _ 4).mul L)
  exact ((V.add M').add (size input (HonestImplementationBits.len input U))).add ((size input J).mul Q)

variable (B : Bank I f A n b r u l k D)
    (bound : ∀ x, cap I d A (n x) (remaining (ProtocolGrid.schedule I.wire f)
      (ExchangeGrammar.rule I.wire f) (n x) (i x)) (t x) (m x) (c x) ≤ l x)

include bound in
theorem lands (x : X) (tape : Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x)))
    (v : Transcript) (s : Word)
    (H : Lands (path S₀ R₀ A (n x) (k x) (i x) tape (t x) (m x) (c x))
      (remaining S₀ R₀ (n x) (i x)) (some (v,s))) :
    sizeOfPlace (some (v,s)) ≤ l x := by
  obtain ⟨h,_,e⟩ := H
  rw [← e]
  apply (many I f A (n x) (k x) tape
    (PreKeyExecution.boundary S₀ (n x) (i x)+1)
    (GuessCircuitRoot.start S₀ R₀ (n x) tape (t x) (m x) (c x))
    (remaining S₀ R₀ (n x) (i x)) h).trans
  exact (Nat.add_le_add_right (launch I f (n x) tape (t x) (m x) (c x)) _).trans (bound x)

include bound B in
theorem safe (x : X) (tape : Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n x))) :
    Safe S₀ R₀ A (n x) (k x) (b x) (i x) (D x) tape (t x) (m x) (c x) := by
  refine ⟨B.room x,?_⟩
  intro v s H
  exact B.good x v s (lands A bound x tape v s H)

end
end OwfCommit.GuessCircuitSafe
