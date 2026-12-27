import OwfCommit.Machines.WordAlgorithms.List

/-! Read variable-size consecutive blocks from a tape. Prefix sums give the offsets, even when a block is empty. -/
namespace OwfCommit.WordAlgorithmSegments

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
open WordAlgorithmList (prefixPart)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α : Type}

def span (s : α → ℕ) (l : List α) := (l.map s).sum

def segments (s : α → ℕ) (g : α → Word → Word) : List α → Word → Word
  | [], _ => []
  | a::l, u => g a (u.take (s a)) ++ segments s g l (u.drop (s a))

theorem span_append (s : α → ℕ) (l t : List α) :
    span s (l++t) = span s l + span s t := by simp [span]

theorem segments_append (s : α → ℕ) (g : α → Word → Word) (l t : List α) (u : Word) :
    segments s g (l++t) u = segments s g l u ++ segments s g t (u.drop (span s l)) := by
  induction l generalizing u with
  | nil => simp [segments,span]
  | cons a l ih =>
    rw [List.cons_append,segments,ih,segments,List.append_assoc,List.drop_drop]
    rfl

def piece (s : α → ℕ) (g : α → Word → Word) (l : List α) (u : Word) (i : Fin l.length) :=
  g (l.get i) ((u.drop (span s (l.take i.val))).take (s (l.get i)))

theorem via (s : α → ℕ) (g : α → Word → Word) (l : List α) (u : Word) :
    segments s g l u = gather (piece s g l u) := by
  induction l generalizing u with
  | nil => simp [segments,gather]
  | cons a l ih =>
    rw [segments,ih,gather,gather,List.ofFn_succ,List.flatten_cons]
    unfold piece
    simp [span]

variable {X : Type} {r : X → ℕ} {u w : X → Word}
    {e : X → α → Word} {l : X → List α} {s : X → α → ℕ} {g : X → α → Word → Word}

structure Widths (r : X → ℕ) (u : X → Word) (e : X → α → Word) (s : X → α → ℕ) : Prop where
  get : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {a : Y → α},
    Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
    Computes (fun y => r (p y)) v (fun y => e (p y) (a y)) →
    Computes (fun y => r (p y)) v (digits fun y => s (p y) (a y))

theorem Widths.sub (D : Widths r u e s) {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun y => r (p y)) v (fun y => u (p y))) :
    Widths (fun y => r (p y)) v (fun y => e (p y)) (fun y => s (p y)) := by
  constructor
  intro Z q v' a h V B
  exact D.get (p ∘ q) (a := a) h (V.seq (U.restrict q)) B

theorem count (input : Fits r u) (L : Data r u e l) (D : Widths r u e s) :
    Computes r u (digits fun x => span (s x) (l x)) :=
  WordAlgorithmList.sum (g := s) input L D.get

theorem read (input : Fits r u) (L : Data r u e l) (D : Widths r u e s) (W : Computes r u w)
    (G : ∀ {Y : Type} (p : Y → X) {v b : Y → Word} {a : Y → α},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Computes (fun y => r (p y)) v (fun y => e (p y) (a y)) →
      Computes (fun y => r (p y)) v b →
      Computes (fun y => r (p y)) v (fun y => g (p y) (a y) (b y))) :
    Computes r u (fun x => segments (s x) (g x) (l x) (w x)) := by
  have N := WordAlgorithmSequence.count input L
  let p := fun i : Range (fun x => (l x).length) => i.1
  let a := fun i => (l (p i)).get i.2
  have h := room input N
  have V := WordAlgorithmPair.tail h
  have J := GateArithmeticTable.index input N
  have U := V.seq (L.restrict p)
  have A := WordAlgorithmSequence.get (i := fun i => i.2) h U J
  have B := count h (prefixPart h U J) (D.sub p V)
  have E := D.get p (a := a) h V A
  have T := take h (drop h (V.seq (W.restrict p)) B) E
  have Z := G p (a := a) h V A T
  exact (WordAlgorithmGather.words input N (w := fun x => piece (s x) (g x) (l x) (w x))
    Z).output (fun _ => (via ..).symm)

end OwfCommit.WordAlgorithmSegments
