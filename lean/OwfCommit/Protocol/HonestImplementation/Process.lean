import OwfCommit.Protocol.HonestImplementation.Pivots
import OwfCommit.Protocol.HonestImplementation.Examine

/-! A bounded register program for the complete observable outcome of the original triangular process. -/
namespace OwfCommit.HonestImplementationProcess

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
open HonestImplementationPivots (tailBits stage initial last)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r m k p : X → ℕ} {u : X → Word} {t : X → Transcript}
    {y : ∀ x, Bits (k x + m x)}

theorem run (input : Fits r u) (M : Computes r u (digits m)) (K : Computes r u (digits k))
    (A : Computes r u (digits p)) (Y : Computes r u (fun x => List.ofFn (y x)))
    (P : History r u t) :
    Computes r u (fun x => report (process (m x) (k x) (p x) (y x) (t x))) := by
  let f := fun x => stage (p x) (y x) (t x)
  have tail := tailPart input P (times input (number input 2) M)
  have init : Computes r u (fun x => f x 0) := by
    apply (natEq input (sizeOfTrace input tail) (number input 0)).output
    intro x
    dsimp only [f]
    rw [initial]
    exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by simp [Nat.sub_eq_zero_iff_le]))
  have bd : Fits (source m r) (WordAlgorithmFold.state m f) :=
    (const (source m r) 2).mono (fun _ => HonestImplementationPivots.bounded ..)
  have result : Computes r u (fun x => f x (m x)) := by
    apply WordAlgorithmFold.fold (f := f) input M init bd
    intro h U J prev
    let q := fun i : Range m => i.1
    let j := fun i : Range m => i.2.val+1
    let z := fun i => tailBits (m := m (q i)) (k := k (q i)) (j i) (y (q i))
    have Delta := minus h (U.seq (M.restrict q)) (plus h J (number h 1))
    have T := tailPart h (U.seq (P.restrict q)) (times h (number h 2) Delta)
    have V := (drop h (U.seq (Y.restrict q)) Delta).output
      (fun i => HonestImplementationPivots.suffix (y (q i)) (show j i ≤ m (q i) from i.2.isLt))
    have G := HonestImplementationExamine.check (y := z) h (plus h (U.seq (K.restrict q)) J)
      (plus h (U.seq (A.restrict q)) Delta) V T
    apply (iteWord h (WordAlgorithmEqual.words h G (literal h [true])) prev G).output
    intro i
    exact (HonestImplementationPivots.next (p i.1) (y i.1) (t i.1) i.2.val i.2.isLt).symm
  exact result.output fun _ => last ..

end OwfCommit.HonestImplementationProcess
