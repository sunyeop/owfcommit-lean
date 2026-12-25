import V19HonestProofCell
import V19HonestProofInterpreter
import V19RoutineProofBind

/-! Generate both encoded openings and the expected public image tree from the native tape. -/
namespace OwfCommit.V19HonestProofDisclose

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
open V19RoutineProofStream (stream combine)
open V19HonestProofImages (skeleton expected)
open V19HonestProofForest (blank)
open TreeOpeningCodec (firstEncode treeEncode unary)
open V19HonestProofCell (initial finalPart initCell endCell first_eq second_eq expected_eq)
open V19HonestProofPreorder (parts)
open V19HonestProofChildren (find)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {T : X → TwoPhaseTape}
    {a : X → Atom} {H : X → Primitives} {p : X → NodeRecord} {l t : X → List Done}

theorem start (input : Fits r u) (A : Parts r u a) (E : Ops r u H) (P : Node r u p) :
    Computes r u (fun x => initial (H x).image (a x) (p x)) := by
  have K := V19RoutineProofSequence.count input A.tile.kids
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
    exact start (p := fun _ => blank) h (V19HonestProofPreorder.parts (a := z) h A)
      (E p h V) (literal h (TreeOpeningCodec.record blank))
  exact G.output (fun _ => expected_eq ..)

theorem firstCell (input : Fits r u) (A : Computes r u (fun x => encode (a x)))
    (E : Engine r u H) (L : Data r u (fun _ => done) l) :
    Found r u (fun _ => id) (fun x => initCell (H x).image (l x) (a x)) := by
  have B := V19HonestProofPreorder.parts (a := a) input A
  have K := V19HonestProofChildren.find input L B.tile.root
  apply V19RoutineProofMapM.map (g := fun x d => initial (H x).image (a x) d.record) input K
  intro Y p d _ D
  have h := Poly.restrict input p
  have G := V19HonestProofPreorder.parts (a := fun y => a (p y)) h (A.restrict p)
  exact start h G (E p h (identity _ _)) (V19HonestProofJob.result (d := d) h D).2

theorem secondCell (input : Fits r u) (A : Computes r u (fun x => encode (a x)))
    (L : Data r u (fun _ => done) l) (M : Data r u (fun _ => done) t) :
    Found r u (fun _ => id) (fun x => endCell (l x) (t x) (a x)) := by
  have B := V19HonestProofPreorder.parts (a := a) input A
  have K := V19HonestProofChildren.find input L B.tile.root
  have J := V19HonestProofChildren.find input M B.tile.root
  apply defaultCase input (present input K) (literal input [])
  · intro x e
    simp [endCell,e,tag]
  intro Y p _ eq
  have h := Poly.restrict input p
  have C : Found (fun y => r (p y)) (fun y => u (p y)) (fun _ => id) (fun y =>
      ((t (p y)).find? (fun d => d.id == (a (p y)).tile.id)).map
        (fun z => finalPart (a (p y)) z.record)) := by
    apply V19RoutineProofMapM.map (g := fun y z => finalPart (a (p y)) z.record)
      h (J.restrict p)
    intro Z q d _ D
    have k := Poly.restrict h q
    have G := V19HonestProofPreorder.parts (a := fun i => a (p (q i))) k (A.restrict (p ∘ q))
    exact stop k G (V19HonestProofJob.result (d := d) k D).2
  apply C.output
  intro y
  dsimp only [endCell]
  rw [eq y]
  cases (t (p y)).find? (fun d => d.id == (a (p y)).tile.id) <;> rfl

theorem firstOpen (input : Fits r u) (U : Pre r u T) (E : Engine r u H)
    (L : Data r u (fun _ => done) l) :
    Found r u (fun _ => firstEncode) (fun x => (T x).firstOpening (H x).image (l x)) := by
  have B := V19RoutineProofMapM.build (f := fun x => initCell (H x).image (l x))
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
  have B := V19RoutineProofMapM.build (f := fun x => endCell (l x) (t x))
    (v := fun _ => id) input U (fun {_} p {_ z} h V A =>
      secondCell (a := z) h A (V.seq (L.restrict p)) (V.seq (M.restrict p)))
  apply B.output
  intro x
  dsimp only
  change tag id (stream _ _) = _
  rw [second_eq (im x)]
  cases (T x).opening (im x) (l x) (t x) <;> rfl

end OwfCommit.V19HonestProofDisclose
