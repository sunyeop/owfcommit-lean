import V19HonestProofAtomJobs
import V19HonestProofPreorder

/-! Generation of both executable schedules from the actual random tape. -/
namespace OwfCommit.V19HonestProofJobData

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
open V19HonestProofTileCode (code placeCode)
open V19RoutineProofSequence (total_cons total_ofFn)
open V19HonestProofCompute (bound7)
open NativeTape.Reader (shapeOf)
open V19HonestProofTiles (place_map gather_map)
open V19RoutineProofSegments (span span_append segments segments_append)
open V19RoutineProofSequence (chunk_append chunk_cons)
open V19Parameters (inputWidth pad)
open V19HonestProofAtoms (Atom flatten leaf encode)
open V19HashProofValid (parts)
open V19HonestProofTapeRead (Post)
open V19HonestProofTileGrid (Layouts)
open V19HonestProofPreorder (Parts Pre)
open V19HonestProofAtomJobs (argFor first second parent jobs1 jobs2 root1 root2)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {T : X → TwoPhaseTape}
    {a : X → Atom} {H : X → Primitives}

theorem sourceWord {im : X → Word → Word} (input : Fits r u) (D : Parts r u a)
    (I : Computes r u (fun x => im x (a x).preimage)) :
    Computes r u (fun x => arg (argFor (im x) (a x))) := by
  have S := cat input (literal input [false]) I
  have C := cat input (literal input [true]) D.tile.kids
  apply (byBit input D.tile.leaf S C).output
  intro x
  cases h : (a x).tile.leaf <;> simp only [argFor,h,Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem firstCode (input : Fits r u) (E : Ops r u H) (D : Parts r u a) :
    Computes r u (fun x => task (first (H x).image (a x))) :=
  Task.assemble (j := fun x => first (H x).image (a x))
    ⟨D.tile.root,D.tile.first,D.first,sourceWord (im := fun x => (H x).image) input D
      (E.image D.preimage)⟩ input

theorem secondCode (input : Fits r u) (D : Parts r u a) :
    Computes r u (fun x => task (second (a x))) :=
  Task.assemble (j := fun x => second (a x))
    ⟨D.tile.root,D.tile.second,D.second,sourceWord (im := fun _ => id) input D D.preimage⟩ input

theorem firstJobs (input : Fits r u) (L : Post r u T) (E : Engine r u H) :
    Data r u (fun _ => task) (fun x => ((T x).firstTree (H x).image).firstOrder) := by
  have S : Data r u (fun _ => encode) (fun x =>
      (flatten true (T x)).filter V19HonestProofAtomJobs.source) := by
    apply V19RoutineProofData.select (b := fun _ => V19HonestProofAtomJobs.source) input L
    intro Y p v z h _ A
    exact (V19HonestProofPreorder.parts (a := z) h A).tile.leaf
  have C : Data r u (fun _ => encode) (fun x => (flatten true (T x)).filter parent) := by
    apply V19RoutineProofData.select (b := fun _ => parent) input L
    intro Y p v z h _ A
    exact neg h (V19HonestProofPreorder.parts (a := z) h A).tile.leaf
  have K := concatenate input S C
  have M := V19RoutineProofData.map (g := fun _ => task) (f := fun x => first (H x).image)
    input K (fun {_} p {_ z} h U A =>
      firstCode h (E p h U) (V19HonestProofPreorder.parts (a := z) h A))
  apply M.output
  intro x
  dsimp only
  rw [List.map_append,(jobs1 ..).1,(jobs1 ..).2]
  rfl

theorem secondJobs (input : Fits r u) (L : Post r u T) :
    Data r u (fun _ => task) (fun x => (T x).secondTree.postorder) := by
  have M := V19RoutineProofData.map (g := fun _ => task) (f := fun _ => second)
    input L (fun {_} _ {_ z} h _ A =>
      secondCode h (V19HonestProofPreorder.parts (a := z) h A))
  exact M.output (fun _ => congrArg (serial task) (jobs2 _))

end OwfCommit.V19HonestProofJobData
