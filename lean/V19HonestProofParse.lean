import V19HonestProofExecute

/-! Polynomial evaluation of the entire reverse traversal, including arbitrary malformed streams. -/
namespace OwfCommit.V19HonestProofParse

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
open V19HonestProofExecute (Engine provided adapt charge charge_poly step_size)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def phase (c : Cursor) (n j : ℕ) := run j (atOffset c (n-j))
def pos (c : Cursor) (n j : ℕ) := atOffset c (n-(j+1))

theorem phase_next (c : Cursor) (n j : ℕ) (h : j < n) :
    phase c n (j+1) = V19HonestProofCursor.execute (pos c n j) (phase c n j) := by
  unfold phase pos
  rw [V19HonestProofCursor.run,show n-j = n-(j+1)+1 by omega,V19HonestProofWalk.next]

theorem final_run (c : Cursor) (n : ℕ) : phase c n n = run n c := by
  rw [phase,Nat.sub_self]
  rfl

theorem spent (c : Cursor) (n : ℕ) (H : Primitives) (b : ℕ)
    (limit : ∀ i : Fin n, charge H (pos c n i.val) ≤ b) (j : ℕ) (ok : j ≤ n) :
    total (packet H) (phase c n j) ≤ j*b := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [phase_next c n j ok,Nat.succ_mul,Nat.add_comm]
    exact (step_size ..).trans (Nat.add_le_add (limit ⟨j,ok⟩) (ih (by omega)))

variable {X : Type} {r n : X → ℕ} {u v w : X → Word} {H : X → Primitives} {c : X → Cursor}

def stepAt (n : X → ℕ) (c : X → Cursor) (i : Range n) := pos (c i.1) (n i.1) i.2.val

def state (H : X → Primitives) (n : X → ℕ) (c : X → Cursor) (x : X) (j : ℕ) :=
  serial (packet (H x)) (phase (c x) (n x) j)

theorem budget (input : Fits r u) (E : Engine r u H) (C : Pair r u c)
    (N : Computes r u (digits n)) : Fits (source n r) (V19RoutineProofFold.state n (state H n c)) := by
  let q := fun i : Range n => i.1
  have h := room input N
  have U := V19RoutineProofPair.tail h
  have O := E q h U
  have J := minus h (lift input N N) (plus h (V19CircuitProofTable.index input N) (number h 1))
  have D : Pair (source n r) (extended n u) (stepAt n c) :=
    walk h (U.seq (C.restrict q)) J
  obtain ⟨a,k,b⟩ := charge_poly h O D
  have B : Poly r (fun x => a*(r x+1)^k) := ⟨a,k,fun _ => le_rfl⟩
  apply ((((size input N).mul B).add (const r 1)).restrict q).mono
  intro i
  rw [V19RoutineProofFold.state,state,V19RoutineProofSequence.serial_size]
  have t := spent (c i.1) (n i.1) (H i.1) (a*(r i.1+1)^k)
    (fun j => b ⟨i.1,j⟩) i.2.val i.2.isLt.le
  exact Nat.succ_le_succ (t.trans (Nat.mul_le_mul_right _ i.2.isLt.le))

theorem traverse (input : Fits r u) (E : Engine r u H) (C : Pair r u c)
    (N : Computes r u (digits n)) : Stack r u H (fun x => run (n x) (c x)) := by
  have A : Computes r u (fun x => state H n c x (n x)) := by
    apply fold (f := state H n c) input N (literal input [false]) (budget input E C N)
    intro h orig J prev
    let p := fun i : Range n => i.1
    have O := E p h orig
    have K := minus h (orig.seq (N.restrict p)) (plus h J (number h 1))
    have D := walk (c := fun i => c i.1) h (orig.seq (C.restrict p)) K
    have L := V19HonestProofExecute.step (l := fun i : Range n => phase (c i.1) (n i.1) i.2.val) h O D prev
    apply L.output
    intro i
    exact congrArg (serial (packet (H i.1))) (phase_next (c i.1) (n i.1) _ i.2.isLt).symm
  exact A.output fun _ => congrArg (serial _) (final_run ..)

theorem bothStreams (input : Fits r u) (E : Engine r u H) (W : Computes r u w)
    (V : Computes r u v) : Stack r u H (fun x => V19HonestProofForest.read (w x) (v x)) :=
  traverse (c := fun x => (w x,v x)) input E (join input W V) (len input W)

theorem firstStream (input : Fits r u) (E : Engine r u H) (W : Computes r u w) :
    Stack r u H (fun x => V19HonestProofForest.readFirst (w x)) :=
  bothStreams input E W (uniformBits input (len input W) false)

end OwfCommit.V19HonestProofParse
