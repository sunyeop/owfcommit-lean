import V19HonestProofPivots
import V19HonestProofExamine

/-! A bounded register program for the complete observable outcome of the original triangular process. -/
namespace OwfCommit.V19HonestProofProcess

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
open V19HonestProofPivots (tailBits stage initial last)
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
  have bd : Fits (source m r) (V19RoutineProofFold.state m f) :=
    (const (source m r) 2).mono (fun _ => V19HonestProofPivots.bounded ..)
  have result : Computes r u (fun x => f x (m x)) := by
    apply V19RoutineProofFold.fold (f := f) input M init bd
    intro h U J prev
    let q := fun i : Range m => i.1
    let j := fun i : Range m => i.2.val+1
    let z := fun i => tailBits (m := m (q i)) (k := k (q i)) (j i) (y (q i))
    have Delta := minus h (U.seq (M.restrict q)) (plus h J (number h 1))
    have T := tailPart h (U.seq (P.restrict q)) (times h (number h 2) Delta)
    have V := (drop h (U.seq (Y.restrict q)) Delta).output
      (fun i => V19HonestProofPivots.suffix (y (q i)) (show j i ≤ m (q i) from i.2.isLt))
    have G := V19HonestProofExamine.check (y := z) h (plus h (U.seq (K.restrict q)) J)
      (plus h (U.seq (A.restrict q)) Delta) V T
    apply (iteWord h (V19RoutineProofEqual.words h G (literal h [true])) prev G).output
    intro i
    exact (V19HonestProofPivots.next (p i.1) (y i.1) (t i.1) i.2.val i.2.isLt).symm
  exact result.output fun _ => last ..

end OwfCommit.V19HonestProofProcess
