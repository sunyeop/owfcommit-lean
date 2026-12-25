import V19RoutineProofTrace
import V19RoutineProofRecords

/-! Uniform list operations on encoded transcripts, for arbitrary message lengths. -/
namespace OwfCommit.V19RoutineProofHistory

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev History {X : Type} (r : X → ℕ) (u : X → Word) (t : X → Transcript) :=
  Computes r u (fun x => record (t x))

variable {X : Type} {r j : X → ℕ} {u v w : X → Word} {t s : X → Transcript}

theorem make (input : Fits r u) (L : Computes r u (digits fun x => (t x).length))
    (V : Computes r u (fun x => body (t x))) : History r u t :=
  V19RoutineProofPair.mk input L V

theorem sizeOfTrace (input : Fits r u) (T : History r u t) :
    Computes r u (digits fun x => (t x).length) :=
  T.seq (V19RoutineProofPair.head (a := fun x => (t x).length) (v := fun x => body (t x))
    (fits_of_computes T input))

theorem content (input : Fits r u) (T : History r u t) :
    Computes r u (fun x => body (t x)) :=
  T.seq (V19RoutineProofPair.tail (a := fun x => (t x).length) (v := fun x => body (t x))
    (fits_of_computes T input))

theorem read (input : Fits r u) (T : History r u t) {i : ∀ x, Fin (t x).length}
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => ((t x).get (i x)).1) ∧
    Computes r u (fun x => ((t x).get (i x)).2) := by
  have V := content input T
  have K := times input (number input 2) J
  exact ⟨(field input V K).output (fun _ => V19RoutineProofTrace.first ..),
    (field input V (plus input K (number input 1))).output (fun _ => V19RoutineProofTrace.second ..)⟩

theorem fromList (input : Fits r u) (L : Computes r u (digits fun x => (t x).length))
    (A : Given r u (fun x => (t x).length) (fun x i => ((t x).get i).1))
    (B : Given r u (fun x => (t x).length) (fun x i => ((t x).get i).2)) : History r u t := by
  have h := room input L
  have V := table input L (f := fun x i => item ((t x).get i)) (cat h (wrap h A) (wrap h B))
  exact make input L (V.output (fun _ => V19RoutineProofTrace.body_index _))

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
    ((cat input (content input T) (content input S)).output (fun _ => (V19RoutineProofTrace.body_append ..).symm))

theorem tailPart (input : Fits r u) (T : History r u t) (J : Computes r u (digits j)) :
    History r u (fun x => (t x).drop (j x)) := by
  have V := scan input (content input T) (times input (number input 2) J)
  exact make input (numEq (minus input (sizeOfTrace input T) J) (fun _ => List.length_drop.symm))
    (V.output fun _ => V19RoutineProofTrace.skip_drop ..)

theorem headPart (input : Fits r u) (T : History r u t) (J : Computes r u (digits j)) :
    History r u (fun x => (t x).take (j x)) := by
  have V := content input T
  have W := content input (tailPart input T J)
  have L := sizeOfTrace input T
  refine make input (numEq (minus input L (minus input L J)) ?_)
    ((take input V (minus input (len input V) (len input W))).output (fun _ => V19RoutineProofTrace.prefix_part ..))
  intro x
  rw [List.length_take]
  omega

theorem equal (input : Fits r u) (T : History r u t) (S : History r u s) :
    Checks r u (fun x => t x = s x) :=
  transfer (words input (content input T) (content input S))
    (fun _ => V19RoutineProofTrace.body_injective.eq_iff)

end OwfCommit.V19RoutineProofHistory
