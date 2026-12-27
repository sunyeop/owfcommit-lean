import OwfCommit.Protocol.HonestImplementation.Tiles
import OwfCommit.Machines.WordAlgorithms.Data

/-! Variable-length serialization of both specifications and the full ordered list of child identifiers. -/
namespace OwfCommit.HonestImplementationTileCode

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
open WordAlgorithmSequence (Data serial chunk total)
open WordAlgorithmGather (gather)
open HonestImplementationCases (Bit Some byTest casesOf defaultCase flag yes no)
open WordAlgorithmList (collect prefixPart concatenate)
open WordAlgorithmScan (project)
open WordAlgorithmFind (tag Found present recover search)
open HonestImplementationNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
open NativeHonestTree (Input)
open HonestImplementationJob (task arg done spec Task unpack)
open HonestImplementationCompress (compress)
open HonestImplementationProgress (report)
open WordAlgorithmMapM (tag_drop)
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open WordAlgorithmSequence (cost total serial_size total_append)
open HonestImplementationJob (specCode readSpec)
open HonestImplementationTraverse (Traversal)
open HonestImplementationSplit (left_eq right_eq prefix_eq)
open HonestImplementationSpec (pick row)
open WordAlgorithmGather (measure)
open HonestImplementationTiles (Tile top list place shift rangeIds rootTile)
open WordAlgorithmData (many vector)
open HonestImplementationSweep (level)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def code (v : Tile) :=
  pack v.id (frame (spec v.first) ++ (frame (spec v.second) ++ v.leaf :: serial ones v.children))

variable {X : Type} {r k z m : X → ℕ} {u : X → Word} {v : X → Tile}
    {l : X → List Tile} {p q : X → NodeSpec}

structure Fields (r : X → ℕ) (u : X → Word) (v : X → Tile) : Prop where
  root : Computes r u (digits fun x => (v x).id)
  first : Spec r u (fun x => (v x).first)
  second : Spec r u (fun x => (v x).second)
  leaf : Bit r u (fun x => (v x).leaf)
  kids : Data r u (fun _ => ones) (fun x => (v x).children)

theorem Fields.word (D : Fields r u v) (input : Fits r u) :
    Computes r u (fun x => code (v x)) :=
  WordAlgorithmPair.mk input D.root (cat input (wrap input (specCode input D.first))
    (cat input (wrap input (specCode input D.second)) (cat input D.leaf D.kids)))

theorem read (input : Fits r u) (V : Computes r u (fun x => code (v x))) :
    Fields r u v := by
  obtain ⟨R,B⟩ := unpack (n := fun x => (v x).id) (v := fun x =>
    frame (spec (v x).first) ++ (frame (spec (v x).second) ++ (v x).leaf :: serial ones (v x).children))
    input V
  obtain ⟨A,B⟩ := project input B
  obtain ⟨C,B⟩ := project input B
  exact ⟨R,readSpec input A,readSpec input C,HonestImplementationPeek.at_head input B,
    drop input B (number input 1)⟩

theorem source (input : Fits r u) (Z : Computes r u (digits z)) (P : Spec r u p) (Q : Spec r u q) :
    Computes r u (fun x => code ⟨z x,p x,q x,true,[]⟩) :=
  Fields.word (v := fun x => ⟨z x,p x,q x,true,[]⟩)
    ⟨Z,P,Q,yes input,literal input [false]⟩ input

theorem parent (input : Fits r u) (Z : Computes r u (digits z)) (K : Computes r u (digits k))
    (M : Computes r u (digits m)) (P : Spec r u p) (Q : Spec r u q) :
    Computes r u (fun x => code (rootTile (z x) (k x) (m x) (p x,q x))) := by
  apply Fields.word (v := fun x => rootTile (z x) (k x) (m x) (p x,q x)) _ input
  refine ⟨Z,P,Q,no input,?_⟩
  have h := room input K
  have J := GateArithmeticTable.index input K
  have I := plus h (lift input K (plus input Z (number input 1))) (times h J (lift input K M))
  exact WordAlgorithmData.vector (e := fun _ => ones)
    (b := fun x i => z x+1+i.val*m x) input K I

theorem translate (input : Fits r u) (Z : Computes r u (digits z))
    (L : Data r u (fun _ => code) l) :
    Data r u (fun _ => code) (fun x => (l x).map (shift (z x))) := by
  apply WordAlgorithmData.map (f := fun x => shift (z x)) input L
  intro Y p w v h U V
  have A := U.seq (Z.restrict p)
  have B := read (v := v) h V
  apply Fields.word (v := fun y => shift (z (p y)) (v y)) _ h
  refine ⟨plus h A B.root,B.first,B.second,B.leaf,?_⟩
  apply WordAlgorithmData.map (g := fun _ => ones) (f := fun y j => z (p y)+j) h B.kids
  intro T q w' a h' U' V'
  exact plus h' (U'.seq (A.restrict q)) (show Computes _ _ (digits a) from V')

theorem copies (input : Fits r u) (K : Computes r u (digits k)) (M : Computes r u (digits m))
    (L : Data r u (fun _ => code) l) :
    Data r u (fun _ => code) (fun x => HonestImplementationTiles.replicate (k x) (m x) (l x)) := by
  have h := room input K
  have J := GateArithmeticTable.index input K
  have I := plus h (number h 1) (times h J (lift input K M))
  let p := fun i : Range k => i.1
  have A := translate h I ((WordAlgorithmPair.tail h).seq (L.restrict p))
  exact many (a := fun x i => (l x).map (shift (1+i.val*m x))) input K A

theorem placeCode (input : Fits r u) (post : Bool) (V : Computes r u (fun x => code (v x)))
    (L : Data r u (fun _ => code) l) :
    Data r u (fun _ => code) (fun x => place post (v x) (l x)) := by
  cases post
  · exact WordAlgorithmSequence.push (a := v) input L V
  · exact concatenate input L (WordAlgorithmData.singleton (z := v) input V)

end OwfCommit.HonestImplementationTileCode
