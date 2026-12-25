import V19GuessProofBank
import V19GuessProofSpan

/-! Explicit root-path budget and its stability on all reachable transcript frames. -/
namespace OwfCommit.V19GuessProofSafe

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

variable {X : Type} {r n k l : X → ℕ} {u m c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (A : Program) {D : Outputs A n}
    {b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {z : ∀ x, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))}

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f

theorem pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {q : Y → X}
    (H : Bank I f A n b r u l k D) (P : Access r u s v q) :
    Bank I f A (fun y => n (q y)) (fun y => b (q y)) s v
      (fun y => l (q y)) (fun y => k (q y)) (fun y => D (q y)) where
  width := P.get H.width
  room y := H.room (q y)
  good y := H.good (q y)
  codes a t c G := H.codes (fun z => q (a z)) t c (P.trans G)

def cap (I : Index F) (d : ℕ → ℕ) (A : Program) (n j : ℕ) (t : Transcript) (m c : Word) :=
  sizeOfRecord t + (16 + 4*m.length + 4*V19HonestReplyWidth.bound I.wire d n) +
    c.length + j * increment I d A n

theorem polynomial {j : X → ℕ} (C : Code I) (W : WidthCode d)
    (input : Fits r u) (N : Computes r u (digits n)) (J : Computes r u (digits j))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c) :
    Poly r (fun x => cap I d A (n x) (j x) (t x) (m x) (c x)) := by
  have P := size input N
  have L := V19GuessProofSpan.replies C W P
  have Q := V19GuessProofSpan.budget C W A P
  have V := ((const _ 2).mul (size input (V19HonestProofBits.len input T))).add (const _ 2)
  have M' := ((const _ 16).add ((const _ 4).mul
    (size input (V19HonestProofBits.len input M)))).add ((const _ 4).mul L)
  exact ((V.add M').add (size input (V19HonestProofBits.len input U))).add ((size input J).mul Q)

variable (B : Bank I f A n b r u l k D)
    (bound : ∀ x, cap I d A (n x) (remaining (V19Grid.schedule I.wire f)
      (V19Abort.rule I.wire f) (n x) (i x)) (t x) (m x) (c x) ≤ l x)

include bound in
theorem lands (x : X) (tape : Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x)))
    (v : Transcript) (s : Word)
    (H : Lands (path S₀ R₀ A (n x) (k x) (i x) tape (t x) (m x) (c x))
      (remaining S₀ R₀ (n x) (i x)) (some (v,s))) :
    sizeOfPlace (some (v,s)) ≤ l x := by
  obtain ⟨h,_,e⟩ := H
  rw [← e]
  apply (many I f A (n x) (k x) tape
    (V19PreKeyExecution.boundary S₀ (n x) (i x)+1)
    (V19GuessProofRoot.start S₀ R₀ (n x) tape (t x) (m x) (c x))
    (remaining S₀ R₀ (n x) (i x)) h).trans
  exact (Nat.add_le_add_right (launch I f (n x) tape (t x) (m x) (c x)) _).trans (bound x)

include bound B in
theorem safe (x : X) (tape : Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))) :
    Safe S₀ R₀ A (n x) (k x) (b x) (i x) (D x) tape (t x) (m x) (c x) := by
  refine ⟨B.room x,?_⟩
  intro v s H
  exact B.good x v s (lands A bound x tape v s H)

end
end OwfCommit.V19GuessProofSafe
