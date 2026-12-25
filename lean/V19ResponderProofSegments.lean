import V19ResponderProofCell
import V19SourceDeviceProofOutcome
import V19ClosingProofLabel
import V19RoutineProofRecords

/-! Parse the complete framed witness before selecting a single local witness. -/
namespace OwfCommit.V19ResponderProofSegments

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofPair V19RoutineProofBit V19RoutineProofSub V19RoutineProofCompare
open V19RoutineProofRelease (literal)
open V19HonestProofBits (both neg)
open V19RoutineProofPredicate
open V19RoutineProofHistory (History tailPart)
open V19RoutineProofGather (same)
open V19HonestProofCases (Some Bit defaultCase andThen)
open V19HonestProofHeaders (Widths)
open V19HonestProofSlots (slot)
open V19HonestProofPacket (masked masked_data)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule


open V19TargetProofSchedule (Num)
open V19PadProofNormalize (Secure)
open V19EndProofModel (Position sender protocol)
open V19UniformSender (Program)
open V19SourceDeviceProof (Second)
open V19FlowProofSpec (record)
open V19UnlistedOpening (publicWord)
open V19HonestProofRecorded (tail)
open V19SecondReadout (Row)
open V19ResponderProofOption (byFlag)
open V19CircuitProofPacket (cat)
open NativeTrialCoupling (castWord)
open GraphWire (parseVector parseFrame frame)
open V19RoutineProofFields (fields guess)
open V19RoutineProofRecords (reconstruct)
open V19RoutineProofScan (field)
open V19FiniteGateSet (basis)

theorem full (L : SharedCommitment.Copies) (n : ℕ) (w : Word) (i : Fin (L.count n)) :
    (L.copyWitness n w i).isSome = (w == fields (guess (L.count n) w)) := by
  by_cases h : w = fields (guess (L.count n) w)
  · rw [show (w == fields (guess (L.count n) w)) = true from beq_iff_eq.mpr h]
    have e := GraphWire.parseVector_append frame parseFrame GraphWire.parseFrame_append
      (guess (L.count n) w) []
    change parseVector parseFrame _ (fields (guess (L.count n) w) ++ []) = _ at e
    rw [List.append_nil,← h] at e
    rw [SharedCommitment.Copies.copyWitness,e]
    rfl
  · rw [show (w == fields (guess (L.count n) w)) = false from by simp [h]]
    unfold SharedCommitment.Copies.copyWitness
    cases e : parseVector parseFrame (L.count n) w with
    | none => rfl
    | some p =>
      obtain ⟨v,t⟩ := p
      by_cases b : t = []
      · subst t
        have a := V19RoutineProofFields.restore e
        have g : guess (L.count n) w = v := by
          funext j
          rw [guess,a,V19RoutineProofFields.nth]
        exact False.elim (h (g.symm ▸ a.trans (List.append_nil _)))
      · simp [b]

variable {X : Type} {r n : X → ℕ} {u w v : X → Word} (L : SharedCommitment.Copies)
    {i : ∀ x, Fin (L.count (n x))}

theorem flag (input : Fits r u) (N : Num r u (fun x => L.count (n x)))
    (V : Computes r u w) :
    Computes r u (fun x => [(L.copyWitness (n x) (w x) (i x)).isSome]) :=
  (same input V (reconstruct input N V)).output
    (fun x => congrArg (fun b => [b]) (full L (n x) (w x) (i x)).symm)

theorem extract (input : Fits r u) (J : Num r u (fun x => (i x).val))
    (V : Computes r u w) (ok : ∀ x, L.copyWitness (n x) (w x) (i x) = some (v x)) :
    Computes r u v :=
  (field input V J).output fun x => V19ClosingProof.guess_eq (ok x)

theorem present {z : ∀ x, Option (Bits (n x))} (input : Fits r u)
    (Z : Computes r u (fun x => record (z x))) :
    Computes r u (fun x => [(z x).isSome]) := by
  apply (take input Z (number input 1)).output
  intro x
  rfl

theorem payload {z : ∀ x, Option (Bits (n x))} {a : ∀ x, Bits (n x)} (input : Fits r u)
    (Z : Computes r u (fun x => record (z x))) (ok : ∀ x, z x = some (a x)) :
    Computes r u (fun x => List.ofFn (a x)) := by
  apply (drop input Z (number input 1)).output
  intro x
  simp [ok,record]

end
end OwfCommit.V19ResponderProofSegments

