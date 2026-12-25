import V19HonestProofDisclose

/-! Extract the private root with fallback or generate the disclosure from completed phases. -/
namespace OwfCommit.V19HonestProofResult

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
open NativeHonestTree (completion send)
open V19HonestProofPublic (original)
open V19HonestProofJobData (firstJobs secondJobs)
open V19HonestProofCases (andThen)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {T : X → TwoPhaseTape}
    {H : X → Primitives} {t w : X → Transcript} {j k : X → List Job}
    {g : X → NativeHonestTree.Tree} {d : ∀ x, Bits (n x)}

theorem decoded {m : ℕ} (a : Word) (b : Bits m) :
    List.ofFn ((decodeBits m a).getD b) = if a.length = m then a else List.ofFn b := by
  by_cases h : a.length = m
  · rw [ite_eq_left h,decodeBits,dite_eq_left h]
    exact of_sized _ h
  · rw [ite_eq_right h,decodeBits,dite_eq_right h]
    rfl

theorem privateBits (input : Fits r u) (J : Data r u (fun _ => task) j) (P : History r u t)
    (G : ∀ x, (g x).id = 0) (D : Computes r u (fun x => List.ofFn (d x))) :
    Computes r u (fun x => List.ofFn ((((g x).completedRoot (j x) (t x)).bind fun a =>
      decodeBits (n x) a.index).getD (d x))) := by
  have C := V19HonestProofInterpreter.completion input J P
  apply defaultCase input (present input C) D
  · intro x e
    simp [NativeHonestTree.Tree.completedRoot,e]
  intro Y p l eq
  have h := Poly.restrict input p
  have L : Data _ _ (fun _ => done) l := recover h (C.restrict p) eq
  have F := V19HonestProofChildren.readKey h L (number h 0)
  apply defaultCase h (present h F) (D.restrict p)
  · intro y e
    simp [NativeHonestTree.Tree.completedRoot,eq y,G,e]
  intro Z q a ea
  have b := Poly.restrict h q
  have W := recover b (F.restrict q) ea
  have N := V19HonestProofBits.width b (D.restrict (p ∘ q))
  apply (iteWord b (natEq b (len b W) N) W (D.restrict (p ∘ q))).output
  intro z
  simp only [NativeHonestTree.Tree.completedRoot,eq (q z),G,Bind.bind,Option.bind,
    ea z,pure,decoded,V19HonestProofChildren.key,Function.comp_apply]

def firstResult (T : TwoPhaseTape) (H : Primitives) (J : List Job) (t : Transcript) :=
  (((completion J t).bind (fun ds => T.firstOpening H.image ds)).map firstEncode).getD []

def secondResult (T : TwoPhaseTape) (H : Primitives) (J K : List Job) (w t : Transcript) :=
  (((completion K t).bind (fun ds => (completion J w).bind
    (fun fs => T.opening H.image fs ds))).map treeEncode).getD []

theorem first (input : Fits r u) (A : Pre r u T) (E : Engine r u H)
    (J : Data r u (fun _ => task) j) (P : History r u t) :
    Computes r u (fun x => firstResult (T x) (H x) (j x) (t x)) := by
  apply V19RoutineProofBind.value (e := fun _ => firstEncode) (o := fun x =>
    (completion (j x) (t x)).bind (fun ds => (T x).firstOpening (H x).image ds)) input
  apply V19RoutineProofBind.bind (g := fun x ds => (T x).firstOpening (H x).image ds)
    input (V19HonestProofInterpreter.completion input J P)
  intro Y p l _ L
  exact V19HonestProofDisclose.firstOpen (T := fun y => T (p y)) (Poly.restrict input p)
    (A.restrict p) (adapt E p (identity _ _)) L

theorem second (input : Fits r u) (A : Pre r u T) (H : X → Primitives)
    (J : Data r u (fun _ => task) j) (K : Data r u (fun _ => task) k)
    (W : History r u w) (P : History r u t) :
    Computes r u (fun x => secondResult (T x) (H x) (j x) (k x) (w x) (t x)) := by
  let f := fun x ds => (completion (j x) (w x)).bind (fun fs => (T x).opening (H x).image fs ds)
  apply V19RoutineProofBind.value (e := fun _ => treeEncode) (o := fun x =>
    (completion (k x) (t x)).bind (f x)) input
  apply V19RoutineProofBind.bind (g := f) input (V19HonestProofInterpreter.completion input K P)
  intro Y p l _ L
  have h := Poly.restrict input p
  have C := V19HonestProofInterpreter.completion input J W
  apply V19RoutineProofBind.bind (g := fun y fs => (T (p y)).opening (H (p y)).image fs (l y))
    h (C.restrict p)
  intro Z q v _ V
  exact V19HonestProofDisclose.secondOpen (T := fun z => T (p (q z))) (Poly.restrict h q)
    (A.restrict (p ∘ q)) (fun z => (H (p (q z))).image) V (L.restrict q)

end OwfCommit.V19HonestProofResult
