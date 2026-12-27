import OwfCommit.Protocol.HonestImplementation.AtomJobs
import OwfCommit.Protocol.HonestImplementation.Preorder

/-! Generation of both executable schedules from the actual random tape. -/
namespace OwfCommit.HonestImplementationJobData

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
open HonestImplementationTileCode (code placeCode)
open WordAlgorithmSequence (total_cons total_ofFn)
open HonestImplementationCompute (bound7)
open NativeTape.Reader (shapeOf)
open HonestImplementationTiles (place_map gather_map)
open WordAlgorithmSegments (span span_append segments segments_append)
open WordAlgorithmSequence (chunk_append chunk_cons)
open ThresholdParameters (inputWidth pad)
open HonestImplementationAtoms (Atom flatten leaf encode)
open IndexedHashCircuitValid (parts)
open HonestImplementationTapeRead (Post)
open HonestImplementationTileGrid (Layouts)
open HonestImplementationPreorder (Parts Pre)
open HonestImplementationAtomJobs (argFor first second parent jobs1 jobs2 root1 root2)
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
      (flatten true (T x)).filter HonestImplementationAtomJobs.source) := by
    apply WordAlgorithmData.select (b := fun _ => HonestImplementationAtomJobs.source) input L
    intro Y p v z h _ A
    exact (HonestImplementationPreorder.parts (a := z) h A).tile.leaf
  have C : Data r u (fun _ => encode) (fun x => (flatten true (T x)).filter parent) := by
    apply WordAlgorithmData.select (b := fun _ => parent) input L
    intro Y p v z h _ A
    exact neg h (HonestImplementationPreorder.parts (a := z) h A).tile.leaf
  have K := concatenate input S C
  have M := WordAlgorithmData.map (g := fun _ => task) (f := fun x => first (H x).image)
    input K (fun {_} p {_ z} h U A =>
      firstCode h (E p h U) (HonestImplementationPreorder.parts (a := z) h A))
  apply M.output
  intro x
  dsimp only
  rw [List.map_append,(jobs1 ..).1,(jobs1 ..).2]
  rfl

theorem secondJobs (input : Fits r u) (L : Post r u T) :
    Data r u (fun _ => task) (fun x => (T x).secondTree.postorder) := by
  have M := WordAlgorithmData.map (g := fun _ => task) (f := fun _ => second)
    input L (fun {_} _ {_ z} h _ A =>
      secondCode h (HonestImplementationPreorder.parts (a := z) h A))
  exact M.output (fun _ => congrArg (serial task) (jobs2 _))

end OwfCommit.HonestImplementationJobData
