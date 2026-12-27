import OwfCommit.Recording.ResponseSampler.Rows
import OwfCommit.Recording.ResponseSampler.Cell
import OwfCommit.Recording.SourceCircuit.Outcome
import OwfCommit.Extraction.QueryReadout.Guard

/-! The chronological source rows of a decoded opening are exactly its finite list of entries. -/
namespace OwfCommit.ResponseSamplerProjection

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
open ResponseSamplerCell (entry)
open ResponseSamplerRows (rows pair shaped)
open HeavySourceContinuation (readings readings_jobs reflectedTree SourceReading tagAt)
open HeavyFreshTrial (Opened encode)
open HeavyReportCount (slotJob slotJob_at)
open ProtectedMiss (sitesAt)
open SampledWitness (Report)
open SourceCompletion (shape)
open TrialWitness (checked_shape)
open NativeTape.Reader (firstSources)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {R : PublicStop.Rule} {n : ℕ}

local notation "A" => ProtocolGrid.schedule I.wire f

variable {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)} {test : OpeningTest}
    (D : Row (ProtocolGrid.schedule I.wire f) R n i test)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true)
    {bit : Bool} {word : Word} (O : D.Checked bit word)

local notation "S" => shape I.wire f n h i

include h O in
theorem length : (rows O.tree).length = sitesAt I f n := by
  have ok : (S).validFirst (FirstTree.ofTree O.tree) = true := (checked_shape D O).1
  rw [← shaped _ _ ok,List.length_map,← List.length_map (f := SourceReading.job),
    readings_jobs _ _ ok]
  exact ProtectedMiss.source_count I f n i h

variable {C : Circuit} (q : Report C (F.width n))

include O in
theorem decoded (ok : reflectedTree I f n i q = some O.tree) :
    encode I f n i h (some q) =
      some (entry n (sitesAt I f n) (rows O.tree) (length D h O)) := by
  have valid : (S).validFirst (FirstTree.ofTree O.tree) = true := (checked_shape D O).1
  apply congrArg some
  funext j
  have slot : (readings S O.tree)[j.val]?.map SourceReading.job = some (slotJob I f n i h j) := by
    rw [← List.getElem?_map,readings_jobs _ _ valid]
    exact slotJob_at I f n i h j
  obtain ⟨a,hit,job⟩ := Option.map_eq_some_iff.mp slot
  have pos : (rows O.tree).get (Fin.cast (length D h O).symm j) = ResponseSamplerRows.pair a := by
    have e : (rows O.tree)[j.val]? = some (ResponseSamplerRows.pair a) := by
      rw [← shaped _ _ valid,List.getElem?_map,hit]
      rfl
    exact (List.getElem?_eq_some_iff.mp e).choose_spec
  dsimp only [encode,Option.map_some,entry]
  rw [pos]
  unfold tagAt
  rw [ok,Option.bind_some,hit,Option.bind_some]
  simp only [ResponseSamplerCell.decode,ResponseSamplerRows.pair]
  cases InteractiveHashing.decodeBits (ThresholdParameters.output n 0) a.first.index with
  | none => rfl
  | some z =>
    cases InteractiveHashing.decodeBits n (a.preimage.take n) with
    | none => rfl
    | some x => simp only [Option.bind_some,Option.map_some,job,ite_true]

theorem absent (ok : reflectedTree I f n i q = none) :
    encode I f n i h (some q) = some (fun _ => none) := by
  simp [encode,tagAt,ok]

end
end OwfCommit.ResponseSamplerProjection
