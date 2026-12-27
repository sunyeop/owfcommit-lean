import OwfCommit.Machines.WordAlgorithms.Trace
import OwfCommit.Machines.WordAlgorithms.Records

/-! Uniform list operations on encoded transcripts, for arbitrary message lengths. -/
namespace OwfCommit.WordAlgorithmHistory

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev History {X : Type} (r : X → ℕ) (u : X → Word) (t : X → Transcript) :=
  Computes r u (fun x => record (t x))

variable {X : Type} {r j : X → ℕ} {u v w : X → Word} {t s : X → Transcript}

theorem make (input : Fits r u) (L : Computes r u (digits fun x => (t x).length))
    (V : Computes r u (fun x => body (t x))) : History r u t :=
  WordAlgorithmPair.mk input L V

theorem sizeOfTrace (input : Fits r u) (T : History r u t) :
    Computes r u (digits fun x => (t x).length) :=
  T.seq (WordAlgorithmPair.head (a := fun x => (t x).length) (v := fun x => body (t x))
    (fits_of_computes T input))

theorem content (input : Fits r u) (T : History r u t) :
    Computes r u (fun x => body (t x)) :=
  T.seq (WordAlgorithmPair.tail (a := fun x => (t x).length) (v := fun x => body (t x))
    (fits_of_computes T input))

theorem read (input : Fits r u) (T : History r u t) {i : ∀ x, Fin (t x).length}
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => ((t x).get (i x)).1) ∧
    Computes r u (fun x => ((t x).get (i x)).2) := by
  have V := content input T
  have K := times input (number input 2) J
  exact ⟨(field input V K).output (fun _ => WordAlgorithmTrace.first ..),
    (field input V (plus input K (number input 1))).output (fun _ => WordAlgorithmTrace.second ..)⟩

theorem fromList (input : Fits r u) (L : Computes r u (digits fun x => (t x).length))
    (A : Given r u (fun x => (t x).length) (fun x i => ((t x).get i).1))
    (B : Given r u (fun x => (t x).length) (fun x i => ((t x).get i).2)) : History r u t := by
  have h := room input L
  have V := table input L (f := fun x i => item ((t x).get i)) (cat h (wrap h A) (wrap h B))
  exact make input L (V.output (fun _ => WordAlgorithmTrace.body_index _))

theorem empty (input : Fits r u) : History r u (fun _ => []) :=
  literal input [false]

theorem singleton (input : Fits r u) (V : Computes r u v) (W : Computes r u w) :
    History r u (fun x => [(v x,w x)]) := by
  apply make (t := fun x => [(v x,w x)]) input (number input 1)
  apply (cat input (wrap input V) (wrap input W)).output
  intro x
  simp [body,item]

theorem concat (input : Fits r u) (T : History r u t) (S : History r u s) :
    History r u (fun x => t x ++ s x) :=
  make input (numEq (plus input (sizeOfTrace input T) (sizeOfTrace input S))
    (fun _ => List.length_append.symm))
    ((cat input (content input T) (content input S)).output (fun _ => (WordAlgorithmTrace.body_append ..).symm))

theorem tailPart (input : Fits r u) (T : History r u t) (J : Computes r u (digits j)) :
    History r u (fun x => (t x).drop (j x)) := by
  have V := scan input (content input T) (times input (number input 2) J)
  exact make input (numEq (minus input (sizeOfTrace input T) J) (fun _ => List.length_drop.symm))
    (V.output fun _ => WordAlgorithmTrace.skip_drop ..)

theorem headPart (input : Fits r u) (T : History r u t) (J : Computes r u (digits j)) :
    History r u (fun x => (t x).take (j x)) := by
  have V := content input T
  have W := content input (tailPart input T J)
  have L := sizeOfTrace input T
  refine make input (numEq (minus input L (minus input L J)) ?_)
    ((take input V (minus input (len input V) (len input W))).output (fun _ => WordAlgorithmTrace.prefix_part ..))
  intro x
  rw [List.length_take]
  omega

theorem equal (input : Fits r u) (T : History r u t) (S : History r u s) :
    Checks r u (fun x => t x = s x) :=
  transfer (words input (content input T) (content input S))
    (fun _ => WordAlgorithmTrace.body_injective.eq_iff)

end OwfCommit.WordAlgorithmHistory
