import OwfCommit.Protocol.HonestImplementation.View

/-! Compute the complete leaf packet, including the image check and both local equations. -/
namespace OwfCommit.HonestImplementationLeaf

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
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open HonestImplementationPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open WordAlgorithmScan (prefixLen)
open HonestImplementationPrefix
open HonestImplementationNode (Node count trimWord)
open WordAlgorithmArray (front)
open HonestImplementationCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open HonestImplementationForest (nodes)
open WordAlgorithmGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open HonestImplementationForest (blank)
open HonestImplementationImages (outline expected expand_wire)
open HonestImplementationView (low high later packet Has View toWire)
open WordAlgorithmGather (size_cat size_many measure)
open WordAlgorithmSequence (cost total serial Data)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u y z : X → Word} {H : X → Primitives} {p q : X → NodeRecord}

theorem leaf (input : Fits r u) (O : Ops r u H)
    (P : Node r u p) (Q : Node r u q) (Y : Computes r u y) (Z : Computes r u z) :
    Has r u H (fun x => Tree.leaf (p x) (q x) (y x) (z x)) := by
  obtain ⟨T,J,_⟩ := HonestImplementationNode.parts input P
  obtain ⟨S,K,_⟩ := HonestImplementationNode.parts input Q
  have A := HonestImplementationNode.label input O P Y
  have B := HonestImplementationNode.label input O Q Z
  have C := same input (O.image Z) Y
  have F := wrap input Y
  have R := HonestImplementationStampCode.observedCode input P Y
  have W := HonestImplementationStampCode.observedCode input Q Z
  have empty := literal input (frame [])
  have tag := literal input [false]
  apply HonestImplementationView.packView input
  refine ⟨cat input (literal input [false]) (cat input P F),cat input Q (wrap input Z),J,K,
    ?_,WordAlgorithmHistory.empty input,?_,cat input (literal input [false])
      (cat input (literal input (TreeOpeningCodec.record blank)) F),A,both input (both input A B) C,
    cat input tag (cat input R empty),cat input tag (cat input W empty)⟩
  · apply (expand_wire input T).output
    intro x
    simp [low,FirstTree.ofTree,NativeHonestTree.FirstTree.sources,toWire]
  · apply (expand_wire input S).output
    intro x
    simp [later,secondRecords,toWire]

end OwfCommit.HonestImplementationLeaf
