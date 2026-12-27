import OwfCommit.Protocol.HonestImplementation.Disclose

/-! Extract the private root with fallback or generate the disclosure from completed phases. -/
namespace OwfCommit.HonestImplementationResult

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
open NativeHonestTree (completion send)
open HonestImplementationPublic (original)
open HonestImplementationJobData (firstJobs secondJobs)
open HonestImplementationCases (andThen)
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
  have C := HonestImplementationInterpreter.completion input J P
  apply defaultCase input (present input C) D
  · intro x e
    simp [NativeHonestTree.Tree.completedRoot,e]
  intro Y p l eq
  have h := Poly.restrict input p
  have L : Data _ _ (fun _ => done) l := recover h (C.restrict p) eq
  have F := HonestImplementationChildren.readKey h L (number h 0)
  apply defaultCase h (present h F) (D.restrict p)
  · intro y e
    simp [NativeHonestTree.Tree.completedRoot,eq y,G,e]
  intro Z q a ea
  have b := Poly.restrict h q
  have W := recover b (F.restrict q) ea
  have N := HonestImplementationBits.width b (D.restrict (p ∘ q))
  apply (iteWord b (natEq b (len b W) N) W (D.restrict (p ∘ q))).output
  intro z
  simp only [NativeHonestTree.Tree.completedRoot,eq (q z),G,Bind.bind,Option.bind,
    ea z,pure,decoded,HonestImplementationChildren.key,Function.comp_apply]

def firstResult (T : TwoPhaseTape) (H : Primitives) (J : List Job) (t : Transcript) :=
  (((completion J t).bind (fun ds => T.firstOpening H.image ds)).map firstEncode).getD []

def secondResult (T : TwoPhaseTape) (H : Primitives) (J K : List Job) (w t : Transcript) :=
  (((completion K t).bind (fun ds => (completion J w).bind
    (fun fs => T.opening H.image fs ds))).map treeEncode).getD []

theorem first (input : Fits r u) (A : Pre r u T) (E : Engine r u H)
    (J : Data r u (fun _ => task) j) (P : History r u t) :
    Computes r u (fun x => firstResult (T x) (H x) (j x) (t x)) := by
  apply WordAlgorithmBind.value (e := fun _ => firstEncode) (o := fun x =>
    (completion (j x) (t x)).bind (fun ds => (T x).firstOpening (H x).image ds)) input
  apply WordAlgorithmBind.bind (g := fun x ds => (T x).firstOpening (H x).image ds)
    input (HonestImplementationInterpreter.completion input J P)
  intro Y p l _ L
  exact HonestImplementationDisclose.firstOpen (T := fun y => T (p y)) (Poly.restrict input p)
    (A.restrict p) (adapt E p (identity _ _)) L

theorem second (input : Fits r u) (A : Pre r u T) (H : X → Primitives)
    (J : Data r u (fun _ => task) j) (K : Data r u (fun _ => task) k)
    (W : History r u w) (P : History r u t) :
    Computes r u (fun x => secondResult (T x) (H x) (j x) (k x) (w x) (t x)) := by
  let f := fun x ds => (completion (j x) (w x)).bind (fun fs => (T x).opening (H x).image fs ds)
  apply WordAlgorithmBind.value (e := fun _ => treeEncode) (o := fun x =>
    (completion (k x) (t x)).bind (f x)) input
  apply WordAlgorithmBind.bind (g := f) input (HonestImplementationInterpreter.completion input K P)
  intro Y p l _ L
  have h := Poly.restrict input p
  have C := HonestImplementationInterpreter.completion input J W
  apply WordAlgorithmBind.bind (g := fun y fs => (T (p y)).opening (H (p y)).image fs (l y))
    h (C.restrict p)
  intro Z q v _ V
  exact HonestImplementationDisclose.secondOpen (T := fun z => T (p (q z))) (Poly.restrict h q)
    (A.restrict (p ∘ q)) (fun z => (H (p (q z))).image) V (L.restrict q)

end OwfCommit.HonestImplementationResult
