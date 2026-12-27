import OwfCommit.Recording.ResponseSampler.Cell
import OwfCommit.Recording.SourceCircuit.Outcome
import OwfCommit.Extraction.QueryReadout.Label
import OwfCommit.Machines.WordAlgorithms.Records

/-! Parse the complete framed witness before selecting a single local witness. -/
namespace OwfCommit.ResponseSamplerSegments

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmPair WordAlgorithmBit WordAlgorithmSub WordAlgorithmCompare
open WordAlgorithmRelease (literal)
open HonestImplementationBits (both neg)
open WordAlgorithmPredicate
open WordAlgorithmHistory (History tailPart)
open WordAlgorithmGather (same)
open HonestImplementationCases (Some Bit defaultCase andThen)
open HonestImplementationHeaders (Widths)
open HonestImplementationSlots (slot)
open HonestImplementationPacket (masked masked_data)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule


open TargetReductionSchedule (Num)
open LengthNormalization (Secure)
open SenderMemoryModel (Position sender protocol)
open SenderMachine (Program)
open SourceCircuit (Second)
open MeasuredProgramSpec (record)
open UnlistedOpening (publicWord)
open HonestImplementationRecorded (tail)
open SecondReadout (Row)
open ResponseSamplerOption (byFlag)
open GateArithmeticPacket (cat)
open NativeTrialCoupling (castWord)
open GraphWire (parseVector parseFrame frame)
open WordAlgorithmFields (fields guess)
open WordAlgorithmRecords (reconstruct)
open WordAlgorithmScan (field)
open FiniteGateSet (basis)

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
        have a := WordAlgorithmFields.restore e
        have g : guess (L.count n) w = v := by
          funext j
          rw [guess,a,WordAlgorithmFields.nth]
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
  (field input V J).output fun x => QueryReadout.guess_eq (ok x)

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
end OwfCommit.ResponseSamplerSegments
