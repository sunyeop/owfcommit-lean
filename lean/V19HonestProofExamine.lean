import V19HonestProofProgress

/-! Compute the exact status at one pivot, including the prompt, parity bit, acknowledgment and malformed cases. -/
namespace OwfCommit.V19HonestProofExamine

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19HonestProofCases (Bit Some byTest defaultCase flag yes no)
open V19HonestProofPeek (single)
open V19HonestProofRow (row_unique tail_row)
open NativeHonestTree (Progress process NodeSpec exchanges)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
open V19HonestProofProgress (examine report finish advance)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n p : X → ℕ} {u w : X → Word} {t : X → Transcript} {b : X → Bool}
    {y : ∀ x, Bits (n x+1)}

theorem closed (input : Fits r u) (B : Bit r u b) (P : History r u t) :
    Computes r u (fun x => finish (b x) (t x)) := by
  have E := natEq input (sizeOfTrace input P) (number input 0)
  obtain ⟨M,A⟩ := V19HonestProofPeek.read input P (number input 0)
  have eq := V19RoutineProofPredicate.and input (V19RoutineProofEqual.words input M B)
    (V19RoutineProofEqual.words input A (literal input []))
  have Z := literal input [false]
  have K := iteWord input eq (literal input [true]) Z
  apply (iteWord input E (cat input Z B) K).output
  intro x
  simp only [finish,Prod.ext_iff,List.isEmpty_iff,List.length_eq_zero_iff]
  split <;> rfl

theorem product (input : Fits r u) (N : Computes r u (digits n))
    (A : Computes r u (digits p)) (V : Computes r u w) (Y : Computes r u (fun x => List.ofFn (y x)))
    (P : History r u t) :
    Computes r u (fun x => ((decodeRow (n x) (p x) (w x)).map fun h =>
      finish (innerProduct (cons true h) (y x)) (t x)).getD [false]) := by
  apply defaultCase input (V19HonestProofRow.valid input A N V) (literal input [false])
  · intro x e
    simp [e]
  intro Z q a e
  have h := Poly.restrict input q
  have R := (drop input V (plus input A (number input 1))).restrict q
  have L : Computes (fun i => r (q i)) (fun i => u (q i)) (fun i => List.ofFn (cons true (a i))) := by
    apply (cat h (literal h [true]) R).output
    intro i
    rw [row_unique (e i),tail_row,List.ofFn_succ]
    simp [cons]
  have K := dot (y := fun i => cons true (a i)) (z := fun i => y (q i)) h L (Y.restrict q)
  apply (closed h K (P.restrict q)).output
  intro i
  simp [e i]

theorem check (input : Fits r u) (N : Computes r u (digits n))
    (A : Computes r u (digits p)) (Y : Computes r u (fun x => List.ofFn (y x)))
    (P : History r u t) :
    Computes r u (fun x => examine (n x) (p x) (y x) (t x)) := by
  obtain ⟨M,V⟩ := V19HonestProofPeek.read input P (number input 0)
  have L := product input N A V Y (tailPart input P (number input 1))
  exact byBit input (V19HonestProofPeek.if_empty input M) L (literal input [false])

end OwfCommit.V19HonestProofExamine
