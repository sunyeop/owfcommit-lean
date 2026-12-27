import OwfCommit.Protocol.HonestImplementation.Cell
import OwfCommit.Protocol.HonestImplementation.Interpreter
import OwfCommit.Machines.WordAlgorithms.Bind

/-! Generate both encoded openings and the expected public image tree from the native tape. -/
namespace OwfCommit.HonestImplementationDisclose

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
open WordAlgorithmStream (stream combine)
open HonestImplementationImages (skeleton expected)
open HonestImplementationForest (blank)
open TreeOpeningCodec (firstEncode treeEncode unary)
open HonestImplementationCell (initial finalPart initCell endCell first_eq second_eq expected_eq)
open HonestImplementationPreorder (parts)
open HonestImplementationChildren (find)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {T : X → TwoPhaseTape}
    {a : X → Atom} {H : X → Primitives} {p : X → NodeRecord} {l t : X → List Done}

theorem start (input : Fits r u) (A : Parts r u a) (E : Ops r u H) (P : Node r u p) :
    Computes r u (fun x => initial (H x).image (a x) (p x)) := by
  have K := WordAlgorithmSequence.count input A.tile.kids
  have W := cat input (literal input [false]) (cat input P (wrap input (E.image A.preimage)))
  have B := cat input (literal input [true]) (cat input P (cat input K (literal input [false])))
  exact byBit input A.tile.leaf W B

theorem stop (input : Fits r u) (A : Parts r u a) (P : Node r u p) :
    Computes r u (fun x => finalPart (a x) (p x)) :=
  byBit input A.tile.leaf (cat input P (wrap input A.preimage)) P

theorem check (input : Fits r u) (U : Pre r u T) (E : Engine r u H) :
    Computes r u (fun x => expected (H x).image (T x)) := by
  have G : Computes r u (fun x => (flatten false (T x)).flatMap
      (fun z => initial (H x).image z blank)) := by
    apply collect (g := fun x z => initial (H x).image z blank) input U
    intro Y p v i h V _ A
    let z := fun y => (flatten false (T (p y))).get (i y)
    exact start (p := fun _ => blank) h (HonestImplementationPreorder.parts (a := z) h A)
      (E p h V) (literal h (TreeOpeningCodec.record blank))
  exact G.output (fun _ => expected_eq ..)

theorem firstCell (input : Fits r u) (A : Computes r u (fun x => encode (a x)))
    (E : Engine r u H) (L : Data r u (fun _ => done) l) :
    Found r u (fun _ => id) (fun x => initCell (H x).image (l x) (a x)) := by
  have B := HonestImplementationPreorder.parts (a := a) input A
  have K := HonestImplementationChildren.find input L B.tile.root
  apply WordAlgorithmMapM.map (g := fun x d => initial (H x).image (a x) d.record) input K
  intro Y p d _ D
  have h := Poly.restrict input p
  have G := HonestImplementationPreorder.parts (a := fun y => a (p y)) h (A.restrict p)
  exact start h G (E p h (identity _ _)) (HonestImplementationJob.result (d := d) h D).2

theorem secondCell (input : Fits r u) (A : Computes r u (fun x => encode (a x)))
    (L : Data r u (fun _ => done) l) (M : Data r u (fun _ => done) t) :
    Found r u (fun _ => id) (fun x => endCell (l x) (t x) (a x)) := by
  have B := HonestImplementationPreorder.parts (a := a) input A
  have K := HonestImplementationChildren.find input L B.tile.root
  have J := HonestImplementationChildren.find input M B.tile.root
  apply defaultCase input (present input K) (literal input [])
  · intro x e
    simp [endCell,e,tag]
  intro Y p _ eq
  have h := Poly.restrict input p
  have C : Found (fun y => r (p y)) (fun y => u (p y)) (fun _ => id) (fun y =>
      ((t (p y)).find? (fun d => d.id == (a (p y)).tile.id)).map
        (fun z => finalPart (a (p y)) z.record)) := by
    apply WordAlgorithmMapM.map (g := fun y z => finalPart (a (p y)) z.record)
      h (J.restrict p)
    intro Z q d _ D
    have k := Poly.restrict h q
    have G := HonestImplementationPreorder.parts (a := fun i => a (p (q i))) k (A.restrict (p ∘ q))
    exact stop k G (HonestImplementationJob.result (d := d) k D).2
  apply C.output
  intro y
  dsimp only [endCell]
  rw [eq y]
  cases (t (p y)).find? (fun d => d.id == (a (p y)).tile.id) <;> rfl

theorem firstOpen (input : Fits r u) (U : Pre r u T) (E : Engine r u H)
    (L : Data r u (fun _ => done) l) :
    Found r u (fun _ => firstEncode) (fun x => (T x).firstOpening (H x).image (l x)) := by
  have B := WordAlgorithmMapM.build (f := fun x => initCell (H x).image (l x))
    (v := fun _ => id) input U (fun {_} p {_ z} h V A =>
      firstCell (a := z) h A (adapt E p V) (V.seq (L.restrict p)))
  apply B.output
  intro x
  dsimp only
  change tag id (stream _ _) = _
  rw [first_eq]
  cases (T x).firstOpening (H x).image (l x) <;> rfl

theorem secondOpen (input : Fits r u) (U : Pre r u T) (im : X → Word → Word)
    (L : Data r u (fun _ => done) l) (M : Data r u (fun _ => done) t) :
    Found r u (fun _ => treeEncode) (fun x => (T x).opening (im x) (l x) (t x)) := by
  have B := WordAlgorithmMapM.build (f := fun x => endCell (l x) (t x))
    (v := fun _ => id) input U (fun {_} p {_ z} h V A =>
      secondCell (a := z) h A (V.seq (L.restrict p)) (V.seq (M.restrict p)))
  apply B.output
  intro x
  dsimp only
  change tag id (stream _ _) = _
  rw [second_eq (im x)]
  cases (T x).opening (im x) (l x) (t x) <;> rfl

end OwfCommit.HonestImplementationDisclose
