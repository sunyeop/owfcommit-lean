import OwfCommit.Machines.WordAlgorithms.Gather

/-! Erase node metadata while retaining branching and leaf images. Equality of these words implements the imagesMatch test. -/
namespace OwfCommit.HonestImplementationImages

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
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open HonestImplementationPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open WordAlgorithmScan (prefixLen)
open HonestImplementationPrefix
open HonestImplementationNode (Node count trimWord)
open WordAlgorithmArray (front)
open HonestImplementationCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open HonestImplementationForest (nodes)
open WordAlgorithmGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open HonestImplementationForest (blank)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def erase : FirstTree → FirstTree
  | .leaf _ y => .leaf blank y
  | .parent _ a v => .parent blank a fun i => erase (v i)

def skeleton (image : Word → Word) : TwoPhaseTape → FirstTree
  | .source _ x _ _ => .leaf blank (image x)
  | .parent _ _ _ a v => .parent blank a fun i => skeleton image (v i)

theorem children_eq {a b : ℕ} (f : Fin a → FirstTree) (g : Fin b → FirstTree) :
    FirstTree.parent blank a f = FirstTree.parent blank b g ↔
      ∃ h : a = b, ∀ i, f i = g (Fin.cast h i) := by
  by_cases e : a = b
  · subst b
    simp [funext_iff]
  · simp [e]

theorem matches_iff (image : Word → Word) (t : TwoPhaseTape) (f : FirstTree) :
    t.imagesMatch image f = true ↔ skeleton image t = erase f := by
  induction t generalizing f with
  | source id x p q =>
    cases f <;> simp [TwoPhaseTape.imagesMatch,skeleton,erase]
  | parent id p q a v ih =>
    cases f with
    | leaf => simp [TwoPhaseTape.imagesMatch,skeleton,erase]
    | parent b n w =>
      rw [TwoPhaseTape.imagesMatch,skeleton,erase,children_eq]
      by_cases e : a = n
      · subst n
        simp [ih]
      · simp [e]

def outline (f : FirstTree) := firstEncode (erase f)
def expected (image : Word → Word) (t : TwoPhaseTape) := firstEncode (skeleton image t)

theorem matches_eq (image : Word → Word) (t : TwoPhaseTape) (f : FirstTree) :
    t.imagesMatch image f = (expected image t == outline f) := by
  apply Bool.eq_iff_iff.mpr
  rw [matches_iff,beq_iff_eq,expected,outline]
  constructor
  · exact congrArg firstEncode
  · intro h
    simpa only [TreeOpeningCodec.firstDecode_encode,Option.some.injEq] using
      congrArg TreeOpeningCodec.firstDecode h

theorem flat_get {α β : Type} (l : List α) (g : α → List β) :
    gather (fun i => g (l.get i)) = l.flatMap g := by
  have e : (List.finRange l.length).map l.get = l := by rw [← List.ofFn_eq_map,List.ofFn_get]
  rw [WordAlgorithmGather.flat]
  simpa only [List.flatMap_map] using congrArg (List.flatMap g) e

variable {X : Type} {r : X → ℕ} {u : X → Word} {t : X → Transcript}

theorem expand_wire (input : Fits r u) (T : History r u t) :
    History r u (fun x => expand (t x)) := by
  let g := fun e : Message × Message => [([],e.2),(e.1,[])]
  have N := sizeOfTrace input T
  have h := room input N
  have U := (WordAlgorithmPair.tail h).seq
    (T.restrict (fun i : Range (fun x => (t x).length) => i.1))
  obtain ⟨A,B⟩ := WordAlgorithmHistory.read (i := fun i => i.2) h U
    (GateArithmeticTable.index input N)
  have D := concat h (singleton h (literal h []) B) (singleton h A (literal h []))
  apply (histories input N (t := fun x i => g ((t x).get i)) D).output
  intro x
  exact congrArg record (flat_get _ g)

end OwfCommit.HonestImplementationImages
