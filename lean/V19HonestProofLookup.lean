import V19HonestProofRow
import V19RoutineProofArray

/-! A clocked implementation of the native transcript lookup, with exact failure behavior. -/
namespace OwfCommit.V19HonestProofLookup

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
open V19HonestProofBack
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p : X → ℕ} {u w v z a : X → Word} {t : X → Transcript}

theorem step_formula (a w v : Word) (p : ℕ) :
    (if decide (a.length = 1) && V19RoutineProofArray.first v then
      grow p (V19RoutineProofArray.first a) w (v.drop 1) else []) = back p (a,w) v := by
  rcases a with _|⟨c,(_|⟨d,f⟩)⟩
  · rfl
  · rcases v with _|⟨(_|_),s⟩ <;> rfl
  · rfl

theorem step (input : Fits r u) (P : Computes r u (digits p)) (A : Computes r u a)
    (W : Computes r u w) (V : Computes r u v) :
    Computes r u (fun x => back (p x) (a x,w x) (v x)) := by
  have tag := both input (natEq input (len input A) (number input 1))
    (V19RoutineProofArray.front input V)
  have b := V19HonestProofRow.growStep input P (V19RoutineProofArray.front input A) W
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
    have S : Fits (source n r) (V19RoutineProofFold.state n f) := by
      apply (B.restrict q).mono
      intro i
      apply (solve_size _ _ _).trans
      exact Nat.succ_le_succ (Nat.add_le_add_left (by simp [q]) _)
    have start : Computes r u (fun x => f x 0) :=
      (cat input (literal input [true]) Z).output (fun _ => (initial ..).symm)
    apply fold (f := f) input N start S
    intro h orig J prev
    have U : History (source n r) (V19RoutineProofFold.cell u n f) (fun i => t i.1) :=
      orig.seq (T.restrict q)
    have L := sizeOfTrace h U
    have K := minus h L (plus h J (number h 1))
    obtain ⟨A,W⟩ := V19RoutineProofHistory.read (i := fun i => i.2.rev) h U K
    apply (step h K A W prev).output
    intro i
    exact (V19HonestProofBack.advance _ _ i.2).symm
  exact (drop input F (number input 1)).output (fun _ => finish ..)

end OwfCommit.V19HonestProofLookup
