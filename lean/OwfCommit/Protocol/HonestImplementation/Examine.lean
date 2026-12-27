import OwfCommit.Protocol.HonestImplementation.Progress

/-! Compute the exact status at one pivot, including the prompt, parity bit, acknowledgment and malformed cases. -/
namespace OwfCommit.HonestImplementationExamine

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open HonestImplementationCases (Bit Some byTest defaultCase flag yes no)
open HonestImplementationPeek (single)
open HonestImplementationRow (row_unique tail_row)
open NativeHonestTree (Progress process NodeSpec exchanges)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
open HonestImplementationProgress (examine report finish advance)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n p : X → ℕ} {u w : X → Word} {t : X → Transcript} {b : X → Bool}
    {y : ∀ x, Bits (n x+1)}

theorem closed (input : Fits r u) (B : Bit r u b) (P : History r u t) :
    Computes r u (fun x => finish (b x) (t x)) := by
  have E := natEq input (sizeOfTrace input P) (number input 0)
  obtain ⟨M,A⟩ := HonestImplementationPeek.read input P (number input 0)
  have eq := WordAlgorithmPredicate.and input (WordAlgorithmEqual.words input M B)
    (WordAlgorithmEqual.words input A (literal input []))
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
  apply defaultCase input (HonestImplementationRow.valid input A N V) (literal input [false])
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
  obtain ⟨M,V⟩ := HonestImplementationPeek.read input P (number input 0)
  have L := product input N A V Y (tailPart input P (number input 1))
  exact byBit input (HonestImplementationPeek.if_empty input M) L (literal input [false])

end OwfCommit.HonestImplementationExamine
