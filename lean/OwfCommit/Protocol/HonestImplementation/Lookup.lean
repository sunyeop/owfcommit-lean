import OwfCommit.Protocol.HonestImplementation.Row
import OwfCommit.Machines.WordAlgorithms.Array

/-! A clocked implementation of the native transcript lookup, with exact failure behavior. -/
namespace OwfCommit.HonestImplementationLookup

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
open HonestImplementationBack
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p : X → ℕ} {u w v z a : X → Word} {t : X → Transcript}

theorem step_formula (a w v : Word) (p : ℕ) :
    (if decide (a.length = 1) && WordAlgorithmArray.first v then
      grow p (WordAlgorithmArray.first a) w (v.drop 1) else []) = back p (a,w) v := by
  rcases a with _|⟨c,(_|⟨d,f⟩)⟩
  · rfl
  · rcases v with _|⟨(_|_),s⟩ <;> rfl
  · rfl

theorem step (input : Fits r u) (P : Computes r u (digits p)) (A : Computes r u a)
    (W : Computes r u w) (V : Computes r u v) :
    Computes r u (fun x => back (p x) (a x,w x) (v x)) := by
  have tag := both input (natEq input (len input A) (number input 1))
    (WordAlgorithmArray.front input V)
  have b := HonestImplementationRow.growStep input P (WordAlgorithmArray.front input A) W
    (drop input V (number input 1))
  apply (byBit input tag b (literal input [])).output
  exact fun _ => step_formula ..

theorem lookup (input : Fits r u) (T : History r u t) (Z : Computes r u z) :
    Computes r u (fun x => NativeTreeProtocol.lookup (t x) (z x)) := by
  let n := fun x => (t x).length
  let f := fun x => partialResult (t x) (z x)
  let q := fun i : Range n => i.1
  have N := sizeOfTrace input T
  have F : Computes r u (fun x => f x (n x)) := by
    have B := ((size input (len input Z)).add (size input N)).add (const r 1)
    have S : Fits (source n r) (WordAlgorithmFold.state n f) := by
      apply (B.restrict q).mono
      intro i
      apply (solve_size _ _ _).trans
      exact Nat.succ_le_succ (Nat.add_le_add_left (by simp [q]) _)
    have start : Computes r u (fun x => f x 0) :=
      (cat input (literal input [true]) Z).output (fun _ => (initial ..).symm)
    apply fold (f := f) input N start S
    intro h orig J prev
    have U : History (source n r) (WordAlgorithmFold.cell u n f) (fun i => t i.1) :=
      orig.seq (T.restrict q)
    have L := sizeOfTrace h U
    have K := minus h L (plus h J (number h 1))
    obtain ⟨A,W⟩ := WordAlgorithmHistory.read (i := fun i => i.2.rev) h U K
    apply (step h K A W prev).output
    intro i
    exact (HonestImplementationBack.advance _ _ i.2).symm
  exact (drop input F (number input 1)).output (fun _ => finish ..)

end OwfCommit.HonestImplementationLookup
