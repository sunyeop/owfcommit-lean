import OwfCommit.Protocol.HonestImplementation.Result
import OwfCommit.Protocol.HonestImplementation.Gate

/-! All six native sender actions on the two-phase tree, with independent fallback blocks. -/
namespace OwfCommit.HonestImplementationDraw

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
open HonestImplementationResult (privateBits firstResult secondResult)
open NativeHonestTree (Program)
open HonestImplementationTreeBits (sourceCode)
open NativeTape.Reader (program sender tree_shape)
open HonestImplementationGate (Encoded)
open ThresholdParameters (depth output widths)
open HonestImplementationBlueprint (selected)
open PublicHashKey IndexedWireHash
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
  ⟨E,HonestImplementationPreorder.order input A D ok,firstJobs input A E,secondJobs input A,zero,P,Q⟩

end OwfCommit.HonestImplementationDraw
