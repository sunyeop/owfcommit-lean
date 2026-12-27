import OwfCommit.Protocol.HonestImplementation.Cursor

/-! Traversal by preorder offset with a decreasing two-stream storage bound. -/
namespace OwfCommit.HonestImplementationWalk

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
open HonestImplementationCursor (advance shorter)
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
  obtain ⟨A,B⟩ := WordAlgorithmSlice.split (u := fun x => (c x).1)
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
  obtain ⟨P,S⟩ := HonestImplementationNode.inspect input (drop input A (number input 1))
  obtain ⟨Q,T⟩ := HonestImplementationNode.inspect input B
  exact ⟨A,front input A,P,Q,S,T,prefixLen input S,
    (WordAlgorithmScan.read input S).1,(WordAlgorithmScan.read input T).1⟩

theorem step (input : Fits r u) (C : Pair r u c) : Pair r u (fun x => advance (c x)) := by
  have D := token input C
  have A := join input (trimWord input D.fstTail) D.sndTail
  have B := join input (WordAlgorithmScan.read input D.fstTail).2.1
    (WordAlgorithmScan.read input D.sndTail).2.1
  apply (byBit input D.kind A B).output
  intro x
  dsimp only
  rw [HonestImplementationCursor.advance]
  split <;> rfl

theorem walk (input : Fits r u) (C : Pair r u c) (J : Computes r u (digits j)) :
    Pair r u (fun x => atOffset (c x) (j x)) := by
  apply WordAlgorithmLoop.iterate (state := fun x i => code (atOffset (c x) i)) input C J
  let v := fun i : Range j => atOffset (c i.1) i.2.val
  have h : Fits (source j r) (fun i => code (v i)) :=
    ((fits_of_computes C input).restrict (fun i : Range j => i.1)).mono (fun _ => size_walk ..)
  exact (step (c := v) h (identity _ _)).output (fun _ => congrArg code (next ..).symm)

end OwfCommit.HonestImplementationWalk
