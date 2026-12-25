import V19HonestProofResult
import V19HonestProofGate

/-! All six native sender actions on the two-phase tree, with independent fallback blocks. -/
namespace OwfCommit.V19HonestProofDraw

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
open V19HonestProofResult (privateBits firstResult secondResult)
open NativeHonestTree (Program)
open V19HonestProofTreeBits (sourceCode)
open NativeTape.Reader (program sender tree_shape)
open V19HonestProofGate (Encoded)
open V19Parameters (depth output widths)
open V19HonestProofBlueprint (selected)
open V19PublicKey V19IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Draw (n : ℕ) where
  tape : TwoPhaseTape
  p : Bits (n+1)
  q : Bits (n+1)

section
variable {n s d : ℕ}

def Draw.read (P : Program n s d) (z : Bits s) : Draw n :=
  ⟨P.tape z,P.padFirst z,P.padSecond z⟩

variable (v : Draw n) (H : Primitives)

def Draw.first := (v.tape.firstTree H.image).firstOrder
def Draw.second := v.tape.secondTree.postorder

def Draw.send₁ (t : Transcript) := send (v.first H) t

def Draw.root₁ (t : Transcript) :=
  (((v.tape.firstTree H.image).completedRoot (v.first H) t).bind (fun a =>
    decodeBits (n+1) a.index)).getD v.p

def Draw.open₁ (t : Transcript) := firstResult v.tape H (v.first H) t

def Draw.ready (f : FirstTree) := f.verify H && v.tape.imagesMatch H.image f

def Draw.send₂ (f : FirstTree) (t : Transcript) :=
  if v.ready H f then send v.second t else []

def Draw.root₂ (f : FirstTree) (t : Transcript) :=
  if v.ready H f then
    ((v.tape.secondTree.completedRoot v.second t).bind (fun a =>
      decodeBits (n+1) a.index)).getD v.q
  else v.q

def Draw.open₂ (f : FirstTree) (t : Transcript) :=
  if v.ready H f then secondResult v.tape H (v.first H) v.second (original f) t else []

theorem Draw.send₂_eq (f : FirstTree) (t : Transcript) :
    (v.tape.secondChecked H f t).message = v.send₂ H f t := by
  unfold TwoPhaseTape.secondChecked Draw.send₂ Draw.ready
  split <;> rfl

theorem Draw.open₂_eq (P : Program n s d) (z : Bits s) (f : FirstTree) (t : Transcript) :
    P.secondOpen H .canonical z f t = (Draw.read P z).open₂ H f t := by
  by_cases h : (f.verify H && (P.tape z).imagesMatch H.image f) = true
  · simp only [Program.secondOpen,TwoPhaseTape.secondChecked,Draw.open₂,Draw.ready,Draw.read,h,ite_true,
      secondResult,completion,Draw.second]
    cases NativeHonestTree.run (P.tape z).secondTree.postorder [] t <;> rfl
  · simp only [Program.secondOpen,Draw.open₂,Draw.ready,Draw.read,h,Bool.false_eq_true,ite_false]
end

variable {X : Type} {r n : X → ℕ} {u : X → Word} {H : X → Primitives}
    {z : ∀ x, Draw (n x)} {t : X → Transcript} {f : X → FirstTree}

structure Computed (r : X → ℕ) (u : X → Word) (H : X → Primitives) (z : ∀ x, Draw (n x)) : Prop where
  engine : Engine r u H
  pre : Pre r u (fun x => (z x).tape)
  jobs₁ : Data r u (fun _ => task) (fun x => (z x).first (H x))
  jobs₂ : Data r u (fun _ => task) (fun x => (z x).second)
  zero : ∀ x, top (shapeOf (z x).tape) = 0
  pad₁ : Computes r u (fun x => List.ofFn (z x).p)
  pad₂ : Computes r u (fun x => List.ofFn (z x).q)

theorem compute (input : Fits r u) (E : Engine r u H)
    (A : Post r u (fun x => (z x).tape)) (D : Layouts r u (fun x => shapeOf (z x).tape))
    (ok : ∀ x, (shapeOf (z x).tape).ids.Nodup)
    (zero : ∀ x, top (shapeOf (z x).tape) = 0)
    (P : Computes r u (fun x => List.ofFn (z x).p))
    (Q : Computes r u (fun x => List.ofFn (z x).q)) : Computed r u H z :=
  ⟨E,V19HonestProofPreorder.order input A D ok,firstJobs input A E,secondJobs input A,zero,P,Q⟩

end OwfCommit.V19HonestProofDraw
