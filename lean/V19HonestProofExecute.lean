import V19HonestProofParent
import V19HonestProofWalk

/-! Execute one token on the stack and charge only the cost of local data, even for malformed inputs. -/
namespace OwfCommit.V19HonestProofExecute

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
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19HonestProofPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open V19RoutineProofScan (prefixLen)
open V19HonestProofPrefix
open V19HonestProofNode (Node count trimWord)
open V19RoutineProofArray (front)
open V19HonestProofCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open V19HonestProofForest (nodes)
open V19RoutineProofGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open V19HonestProofForest (blank)
open V19HonestProofImages (outline expected expand_wire)
open V19HonestProofView (low high later packet Has View toWire)
open V19RoutineProofGather (size_cat size_many measure)
open V19RoutineProofSequence (cost total serial Data)
open V19HonestProofAccount (low_parent high_parent later_parent outline_parent parent_cost)
open V19HonestProofWalk (Pair Token atOffset walk token)
open V19HonestProofParent (Stack)
open V19HonestProofAccount (zero)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def leaf (c : Cursor) : Tree :=
  .leaf (node (left c)) (node (right c)) (value (ltail c)) (value (rtail c))

def header (c : Cursor) := V19HonestProofAccount.zero (node (left c)) (node (right c))

def charge (H : Primitives) (c : Cursor) := cost (packet H) (leaf c) + cost (packet H) (header c)

theorem merge_size (H : Primitives) (p q : NodeRecord) (a : ℕ) (l : List Tree) :
    total (packet H) (merge p q a l) ≤
      cost (packet H) (V19HonestProofAccount.zero p q) + total (packet H) l := by
  unfold merge
  split
  · rename_i h
    have before : total (packet H) l =
        (∑ i, cost (packet H) (sub l a h i)) + total (packet H) (l.drop a) := by
      rw [← V19RoutineProofSequence.total_ofFn,V19HonestProofCursor.first_part,
        ← V19RoutineProofSequence.total_append,List.take_append_drop]
    rw [V19RoutineProofSequence.total_cons,before,← Nat.add_assoc]
    exact Nat.add_le_add_right (parent_cost p q (sub l a h) H) _
  · exact Nat.le_add_left _ _

theorem step_size (H : Primitives) (c : Cursor) (l : List Tree) :
    total (packet H) (execute c l) ≤ charge H c + total (packet H) l := by
  unfold V19HonestProofCursor.execute charge
  split
  · exact Nat.le_add_left _ _
  · split
    · exact (merge_size ..).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    · rw [V19RoutineProofSequence.total_cons]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _

variable {X : Type} {r : X → ℕ} {u : X → Word} {H : X → Primitives} {t : X → Tree}
    {l : X → List Tree} {c : X → Cursor}

theorem cost_poly (input : Fits r u) (A : Has r u H t) :
    Poly r (fun x => cost (packet (H x)) (t x)) :=
  ((const r 2).mul (fits_of_computes A input)).add (const r 2)

theorem local_leaf (input : Fits r u) (O : Ops r u H) (D : Token r u c) :
    Has r u H (fun x => leaf (c x)) :=
  V19HonestProofLeaf.leaf input O D.fstNode D.sndNode D.y D.x

theorem charge_poly (input : Fits r u) (O : Ops r u H) (C : Pair r u c) :
    Poly r (fun x => charge (H x) (c x)) := by
  have D := token input C
  have U := V19HonestProofParent.empty input O D.fstNode D.sndNode
  exact (cost_poly input (local_leaf input O D)).add (cost_poly input U)

theorem step (input : Fits r u) (O : Ops r u H) (C : Pair r u c) (L : Stack r u H l) :
    Stack r u H (fun x => execute (c x) (l x)) := by
  have D := token input C
  have S := V19RoutineProofSequence.push input L (local_leaf input O D)
  have T := V19HonestProofParent.combine input O D.fstNode D.sndNode D.width L
  apply (V19RoutineProofArray.test input D.first L (byBit input D.kind T S)).output
  intro x
  dsimp only
  rw [V19HonestProofCursor.execute]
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

theorem install {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : V19PublicKey.Index F}
    {f : FunctionFamily d} {m : X → ℕ}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : V19IndexedWireHash.Code I) (W : WidthCode d) (N : Computes r u (digits m)) :
    Engine r u (fun x => (V19Grid.schedule I.wire f).primitives (m x)) := by
  intro Y p v h A
  exact V19HonestProofPrimitives.build hf C W h (A.seq (N.restrict p))

end OwfCommit.V19HonestProofExecute
