import OwfCommit.Arguments.PermutationIndex.Table
import OwfCommit.Machines.WordAlgorithms.Data

/-! Compile rank decoding and both identity fallback branches to a uniform finite register program. -/
namespace OwfCommit.PermutationIndexRoute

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
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open WordAlgorithmSequence (Data serial total serial_size total_ofFn)
open HonestImplementationJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open PermutationIndexDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
open PermutationIndexReduce (shrink)
open HonestImplementationCases (Bit)
open PermutationIndexTable (tableOf perm bump digit)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n d : X → ℕ} {u w : X → Word} {s : ∀ x, Trial (n x)} {b : X → Bool}

theorem compute_digit (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => digit (w x) (n x)) :=
  (PermutationIndexLong.compiled input (PermutationIndexReduce.reduce input W N)
    (plus input N (number input 1)) (fun _ => Nat.succ_pos _)).1

theorem shift {l : X → List ℕ} (input : Fits r u) (D : Computes r u (digits d))
    (T : Data r u (fun _ => ones) l) :
    Data r u (fun _ => ones) (fun x => (l x).map (bump (d x))) := by
  apply WordAlgorithmData.map (f := fun x => bump (d x)) input T
  intro Y p v z h V E
  have I := plus h (show Computes _ _ (digits z) from E) (number h 1)
  have P := natEq h I (V.seq (D.restrict p))
  apply (iteWord h P (number h 0) I).output
  intro y
  simp only [digits,bump]
  split <;> rfl

theorem route (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Data r u (fun _ => ones) (fun x => tableOf (perm (w x) (n x))) := by
  let f := fun x j => serial ones (tableOf (perm (w x) j))
  have bd : Fits (source n r) (WordAlgorithmFold.state n f) := by
    have J := WordAlgorithmTable.within (size input N)
    apply ((J.mul (((const _ 2).mul J).add (const _ 2))).add (const _ 1)).mono
    exact fun _ => PermutationIndexTable.bound _
  have Z : Computes r u (fun x => f x 0) := by
    apply (literal input [false]).output
    intro x
    simp only [f,tableOf,List.ofFn_zero]
    rfl
  apply WordAlgorithmFold.fold (f := f) input N Z bd
  intro h U J prev
  have D := compute_digit h (U.seq (W.restrict (fun i : Range n => i.1))) J
  have T := shift (l := fun i : Range n => tableOf (perm (w i.1) i.2.val)) h D prev
  have C := WordAlgorithmSequence.push (a := fun i => digit (w i.1) i.2.val) h T D
  exact C.output (fun i => congrArg (serial ones) (PermutationIndexTable.next _ _).symm)

theorem trivialRoute (input : Fits r u) (N : Computes r u (digits n)) :
    Data r u (fun _ => ones) (fun x => tableOf (h := n x) (Equiv.refl _)) :=
  WordAlgorithmData.vector (b := fun _ i => i.val) input N (GateArithmeticTable.index input N)

theorem select (input : Fits r u) (N : Computes r u (digits n)) (B : Bit r u b)
    (S : Computes r u (fun x => List.ofFn (s x))) :
    Data r u (fun _ => ones)
      (fun x => tableOf (PermutationTapeMachine.finish (n x) (b x,s x))) := by
  have T := trivialRoute input N
  have V := route input S N
  have P := PermutationIndexReduce.test input S N
  apply (byBit input B (iteWord input P V T) T).output
  intro x
  simp only [PermutationTapeMachine.finish,perm,value_vector]
  by_cases ok : (binary _ (s x)).val < (n x).factorial
  · cases b x <;> simp [ok,Nat.mod_eq_of_lt ok]
  · cases b x <;> simp [ok]

end OwfCommit.PermutationIndexRoute
