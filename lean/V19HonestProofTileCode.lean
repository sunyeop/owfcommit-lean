import V19HonestProofTiles
import V19RoutineProofData

/-! Variable-length serialization of both specifications and the full ordered list of child identifiers. -/
namespace OwfCommit.V19HonestProofTileCode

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
open V19RoutineProofSequence (Data serial chunk total)
open V19RoutineProofGather (gather)
open V19HonestProofCases (Bit Some byTest casesOf defaultCase flag yes no)
open V19RoutineProofList (collect prefixPart concatenate)
open V19RoutineProofScan (project)
open V19RoutineProofFind (tag Found present recover search)
open V19HonestProofNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
open NativeHonestTree (Input)
open V19HonestProofJob (task arg done spec Task unpack)
open V19HonestProofCompress (compress)
open V19HonestProofProgress (report)
open V19RoutineProofMapM (tag_drop)
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open V19RoutineProofSequence (cost total serial_size total_append)
open V19HonestProofJob (specCode readSpec)
open V19HonestProofTraverse (Traversal)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open V19HonestProofSpec (pick row)
open V19RoutineProofGather (measure)
open V19HonestProofTiles (Tile top list place shift rangeIds rootTile)
open V19RoutineProofData (many vector)
open V19HonestProofSweep (level)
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
  V19RoutineProofPair.mk input D.root (cat input (wrap input (specCode input D.first))
    (cat input (wrap input (specCode input D.second)) (cat input D.leaf D.kids)))

theorem read (input : Fits r u) (V : Computes r u (fun x => code (v x))) :
    Fields r u v := by
  obtain ⟨R,B⟩ := unpack (n := fun x => (v x).id) (v := fun x =>
    frame (spec (v x).first) ++ (frame (spec (v x).second) ++ (v x).leaf :: serial ones (v x).children))
    input V
  obtain ⟨A,B⟩ := project input B
  obtain ⟨C,B⟩ := project input B
  exact ⟨R,readSpec input A,readSpec input C,V19HonestProofPeek.at_head input B,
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
  have J := V19CircuitProofTable.index input K
  have I := plus h (lift input K (plus input Z (number input 1))) (times h J (lift input K M))
  exact V19RoutineProofData.vector (e := fun _ => ones)
    (b := fun x i => z x+1+i.val*m x) input K I

theorem translate (input : Fits r u) (Z : Computes r u (digits z))
    (L : Data r u (fun _ => code) l) :
    Data r u (fun _ => code) (fun x => (l x).map (shift (z x))) := by
  apply V19RoutineProofData.map (f := fun x => shift (z x)) input L
  intro Y p w v h U V
  have A := U.seq (Z.restrict p)
  have B := read (v := v) h V
  apply Fields.word (v := fun y => shift (z (p y)) (v y)) _ h
  refine ⟨plus h A B.root,B.first,B.second,B.leaf,?_⟩
  apply V19RoutineProofData.map (g := fun _ => ones) (f := fun y j => z (p y)+j) h B.kids
  intro T q w' a h' U' V'
  exact plus h' (U'.seq (A.restrict q)) (show Computes _ _ (digits a) from V')

theorem copies (input : Fits r u) (K : Computes r u (digits k)) (M : Computes r u (digits m))
    (L : Data r u (fun _ => code) l) :
    Data r u (fun _ => code) (fun x => V19HonestProofTiles.replicate (k x) (m x) (l x)) := by
  have h := room input K
  have J := V19CircuitProofTable.index input K
  have I := plus h (number h 1) (times h J (lift input K M))
  let p := fun i : Range k => i.1
  have A := translate h I ((V19RoutineProofPair.tail h).seq (L.restrict p))
  exact many (a := fun x i => (l x).map (shift (1+i.val*m x))) input K A

theorem placeCode (input : Fits r u) (post : Bool) (V : Computes r u (fun x => code (v x)))
    (L : Data r u (fun _ => code) l) :
    Data r u (fun _ => code) (fun x => place post (v x) (l x)) := by
  cases post
  · exact V19RoutineProofSequence.push (a := v) input L V
  · exact concatenate input L (V19RoutineProofData.singleton (z := v) input V)

end OwfCommit.V19HonestProofTileCode
