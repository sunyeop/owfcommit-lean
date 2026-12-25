import V19HonestProofCursor

/-! Traversal by preorder offset with a decreasing two-stream storage bound. -/
namespace OwfCommit.V19HonestProofWalk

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
open V19HonestProofCursor (advance shorter)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def atOffset (c : Cursor) (j : ℕ) : Cursor := advance^[j] c

theorem next (c : Cursor) (j : ℕ) : atOffset c (j+1) = advance (atOffset c j) :=
  Function.iterate_succ_apply' ..

theorem size_next (c : Cursor) : (code (advance c)).length ≤ (code c).length := by
  simp only [code,joinedLen]
  have h := shorter c
  omega

theorem size_walk (c : Cursor) (j : ℕ) : (code (atOffset c j)).length ≤ (code c).length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [next]; exact (size_next _).trans ih

variable {X : Type} {r j : X → ℕ} {u w v : X → Word} {c : X → Cursor}

abbrev Pair (r : X → ℕ) (u : X → Word) (c : X → Cursor) :=
  Computes r u (fun x => code (c x))

theorem parts (input : Fits r u) (C : Pair r u c) :
    Computes r u (fun x => (c x).1) ∧ Computes r u (fun x => (c x).2) := by
  obtain ⟨A,B⟩ := V19RoutineProofSlice.split (u := fun x => (c x).1)
    (v := fun x => (c x).2) (fits_of_computes C input)
  exact ⟨C.seq A,C.seq B⟩

structure Token (r : X → ℕ) (u : X → Word) (c : X → Cursor) : Prop where
  first : Computes r u (fun x => (c x).1)
  kind : Computes r u (fun x => [tag (c x)])
  fstNode : Node r u (fun x => node (left (c x)))
  sndNode : Node r u (fun x => node (right (c x)))
  fstTail : Computes r u (fun x => ltail (c x))
  sndTail : Computes r u (fun x => rtail (c x))
  width : Computes r u (digits fun x => arity (c x))
  y : Computes r u (fun x => value (ltail (c x)))
  x : Computes r u (fun x => value (rtail (c x)))

theorem token (input : Fits r u) (C : Pair r u c) : Token r u c := by
  obtain ⟨A,B⟩ := parts input C
  obtain ⟨P,S⟩ := V19HonestProofNode.inspect input (drop input A (number input 1))
  obtain ⟨Q,T⟩ := V19HonestProofNode.inspect input B
  exact ⟨A,front input A,P,Q,S,T,prefixLen input S,
    (V19RoutineProofScan.read input S).1,(V19RoutineProofScan.read input T).1⟩

theorem step (input : Fits r u) (C : Pair r u c) : Pair r u (fun x => advance (c x)) := by
  have D := token input C
  have A := join input (trimWord input D.fstTail) D.sndTail
  have B := join input (V19RoutineProofScan.read input D.fstTail).2.1
    (V19RoutineProofScan.read input D.sndTail).2.1
  apply (byBit input D.kind A B).output
  intro x
  dsimp only
  rw [V19HonestProofCursor.advance]
  split <;> rfl

theorem walk (input : Fits r u) (C : Pair r u c) (J : Computes r u (digits j)) :
    Pair r u (fun x => atOffset (c x) (j x)) := by
  apply V19RoutineProofLoop.iterate (state := fun x i => code (atOffset (c x) i)) input C J
  let v := fun i : Range j => atOffset (c i.1) i.2.val
  have h : Fits (source j r) (fun i => code (v i)) :=
    ((fits_of_computes C input).restrict (fun i : Range j => i.1)).mono (fun _ => size_walk ..)
  exact (step (c := v) h (identity _ _)).output (fun _ => congrArg code (next ..).symm)

end OwfCommit.V19HonestProofWalk
