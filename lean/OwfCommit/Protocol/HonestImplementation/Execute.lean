import OwfCommit.Protocol.HonestImplementation.Parent
import OwfCommit.Protocol.HonestImplementation.Walk

/-! Execute one token on the stack and charge only the cost of local data, even for malformed inputs. -/
namespace OwfCommit.HonestImplementationExecute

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
open HonestImplementationImages (outline expected expand_wire)
open HonestImplementationView (low high later packet Has View toWire)
open WordAlgorithmGather (size_cat size_many measure)
open WordAlgorithmSequence (cost total serial Data)
open HonestImplementationAccount (low_parent high_parent later_parent outline_parent parent_cost)
open HonestImplementationWalk (Pair Token atOffset walk token)
open HonestImplementationParent (Stack)
open HonestImplementationAccount (zero)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def leaf (c : Cursor) : Tree :=
  .leaf (node (left c)) (node (right c)) (value (ltail c)) (value (rtail c))

def header (c : Cursor) := HonestImplementationAccount.zero (node (left c)) (node (right c))

def charge (H : Primitives) (c : Cursor) := cost (packet H) (leaf c) + cost (packet H) (header c)

theorem merge_size (H : Primitives) (p q : NodeRecord) (a : ℕ) (l : List Tree) :
    total (packet H) (merge p q a l) ≤
      cost (packet H) (HonestImplementationAccount.zero p q) + total (packet H) l := by
  unfold merge
  split
  · rename_i h
    have before : total (packet H) l =
        (∑ i, cost (packet H) (sub l a h i)) + total (packet H) (l.drop a) := by
      rw [← WordAlgorithmSequence.total_ofFn,HonestImplementationCursor.first_part,
        ← WordAlgorithmSequence.total_append,List.take_append_drop]
    rw [WordAlgorithmSequence.total_cons,before,← Nat.add_assoc]
    exact Nat.add_le_add_right (parent_cost p q (sub l a h) H) _
  · exact Nat.le_add_left _ _

theorem step_size (H : Primitives) (c : Cursor) (l : List Tree) :
    total (packet H) (execute c l) ≤ charge H c + total (packet H) l := by
  unfold HonestImplementationCursor.execute charge
  split
  · exact Nat.le_add_left _ _
  · split
    · exact (merge_size ..).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    · rw [WordAlgorithmSequence.total_cons]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _

variable {X : Type} {r : X → ℕ} {u : X → Word} {H : X → Primitives} {t : X → Tree}
    {l : X → List Tree} {c : X → Cursor}

theorem cost_poly (input : Fits r u) (A : Has r u H t) :
    Poly r (fun x => cost (packet (H x)) (t x)) :=
  ((const r 2).mul (fits_of_computes A input)).add (const r 2)

theorem local_leaf (input : Fits r u) (O : Ops r u H) (D : Token r u c) :
    Has r u H (fun x => leaf (c x)) :=
  HonestImplementationLeaf.leaf input O D.fstNode D.sndNode D.y D.x

theorem charge_poly (input : Fits r u) (O : Ops r u H) (C : Pair r u c) :
    Poly r (fun x => charge (H x) (c x)) := by
  have D := token input C
  have U := HonestImplementationParent.empty input O D.fstNode D.sndNode
  exact (cost_poly input (local_leaf input O D)).add (cost_poly input U)

theorem step (input : Fits r u) (O : Ops r u H) (C : Pair r u c) (L : Stack r u H l) :
    Stack r u H (fun x => execute (c x) (l x)) := by
  have D := token input C
  have S := WordAlgorithmSequence.push input L (local_leaf input O D)
  have T := HonestImplementationParent.combine input O D.fstNode D.sndNode D.width L
  apply (WordAlgorithmArray.test input D.first L (byBit input D.kind T S)).output
  intro x
  dsimp only
  rw [HonestImplementationCursor.execute]
  split
  · rfl
  · split <;> rfl

def Engine (r : X → ℕ) (u : X → Word) (H : X → Primitives) : Prop :=
  ∀ {Y : Type} (p : Y → X) {v : Y → Word}, Fits (fun y => r (p y)) v →
    Computes (fun y => r (p y)) v (fun y => u (p y)) →
    Ops (fun y => r (p y)) v (fun y => H (p y))

theorem provided (input : Fits r u) (E : Engine r u H) : Ops r u H :=
  E id input (identity r u)

theorem adapt (E : Engine r u H) {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun y => r (p y)) v (fun y => u (p y))) :
    Engine (fun y => r (p y)) v (fun y => H (p y)) :=
  fun {_} q {_} h A => E (fun z => p (q z)) h (A.seq (U.restrict q))

theorem install {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : PublicHashKey.Index F}
    {f : FunctionFamily d} {m : X → ℕ}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : IndexedWireHash.Code I) (W : WidthCode d) (N : Computes r u (digits m)) :
    Engine r u (fun x => (ProtocolGrid.schedule I.wire f).primitives (m x)) := by
  intro Y p v h A
  exact HonestImplementationPrimitives.build hf C W h (A.seq (N.restrict p))

end OwfCommit.HonestImplementationExecute
