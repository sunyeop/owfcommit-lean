import V19HonestProofView

/-! Compute the complete leaf packet, including the image check and both local equations. -/
namespace OwfCommit.V19HonestProofLeaf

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
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19HonestProofPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open V19RoutineProofScan (prefixLen)
open V19HonestProofPrefix
open V19HonestProofNode (Node count trimWord)
open V19RoutineProofArray (front)
open V19HonestProofCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open V19HonestProofForest (nodes)
open V19RoutineProofGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open V19HonestProofForest (blank)
open V19HonestProofImages (outline expected expand_wire)
open V19HonestProofView (low high later packet Has View toWire)
open V19RoutineProofGather (size_cat size_many measure)
open V19RoutineProofSequence (cost total serial Data)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u y z : X → Word} {H : X → Primitives} {p q : X → NodeRecord}

theorem leaf (input : Fits r u) (O : Ops r u H)
    (P : Node r u p) (Q : Node r u q) (Y : Computes r u y) (Z : Computes r u z) :
    Has r u H (fun x => Tree.leaf (p x) (q x) (y x) (z x)) := by
  obtain ⟨T,J,_⟩ := V19HonestProofNode.parts input P
  obtain ⟨S,K,_⟩ := V19HonestProofNode.parts input Q
  have A := V19HonestProofNode.label input O P Y
  have B := V19HonestProofNode.label input O Q Z
  have C := same input (O.image Z) Y
  have F := wrap input Y
  have R := V19HonestProofStampCode.observedCode input P Y
  have W := V19HonestProofStampCode.observedCode input Q Z
  have empty := literal input (frame [])
  have tag := literal input [false]
  apply V19HonestProofView.packView input
  refine ⟨cat input (literal input [false]) (cat input P F),cat input Q (wrap input Z),J,K,
    ?_,V19RoutineProofHistory.empty input,?_,cat input (literal input [false])
      (cat input (literal input (TreeOpeningCodec.record blank)) F),A,both input (both input A B) C,
    cat input tag (cat input R empty),cat input tag (cat input W empty)⟩
  · apply (expand_wire input T).output
    intro x
    simp [low,FirstTree.ofTree,NativeHonestTree.FirstTree.sources,toWire]
  · apply (expand_wire input S).output
    intro x
    simp [later,secondRecords,toWire]

end OwfCommit.V19HonestProofLeaf
