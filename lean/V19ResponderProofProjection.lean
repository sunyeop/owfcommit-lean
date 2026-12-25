import V19ResponderProofRows
import V19ResponderProofCell
import V19SourceDeviceProofOutcome
import V19ClosingProofGuard

/-! The chronological source rows of a decoded opening are exactly its finite list of entries. -/
namespace OwfCommit.V19ResponderProofProjection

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
open V19ResponderProofCell (entry)
open V19ResponderProofRows (rows pair shaped)
open V19HeavySourceContinuation (readings readings_jobs reflectedTree SourceReading tagAt)
open V19HeavyFreshTrial (Opened encode)
open V19HeavyReportCount (slotJob slotJob_at)
open V19ProtectedMiss (sitesAt)
open V19SampledWitness (Report)
open V19SourceClock (shape)
open V19TrialWitness (checked_shape)
open NativeTape.Reader (firstSources)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {R : PublicStop.Rule} {n : ℕ}

local notation "A" => V19Grid.schedule I.wire f

variable {i : Fin ((V19Grid.schedule I.wire f).copies.count n)} {test : OpeningTest}
    (D : Row (V19Grid.schedule I.wire f) R n i test)
    (h : (V19Grid.schedule I.wire f).normal n = true)
    {bit : Bool} {word : Word} (O : D.Checked bit word)

local notation "S" => shape I.wire f n h i

include h O in
theorem length : (rows O.tree).length = sitesAt I f n := by
  have ok : (S).validFirst (FirstTree.ofTree O.tree) = true := (checked_shape D O).1
  rw [← shaped _ _ ok,List.length_map,← List.length_map (f := SourceReading.job),
    readings_jobs _ _ ok]
  exact V19ProtectedMiss.source_count I f n i h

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
  have pos : (rows O.tree).get (Fin.cast (length D h O).symm j) = V19ResponderProofRows.pair a := by
    have e : (rows O.tree)[j.val]? = some (V19ResponderProofRows.pair a) := by
      rw [← shaped _ _ valid,List.getElem?_map,hit]
      rfl
    exact (List.getElem?_eq_some_iff.mp e).choose_spec
  dsimp only [encode,Option.map_some,entry]
  rw [pos]
  unfold tagAt
  rw [ok,Option.bind_some,hit,Option.bind_some]
  simp only [V19ResponderProofCell.decode,V19ResponderProofRows.pair]
  cases InteractiveHashing.decodeBits (V19Parameters.output n 0) a.first.index with
  | none => rfl
  | some z =>
    cases InteractiveHashing.decodeBits n (a.preimage.take n) with
    | none => rfl
    | some x => simp only [Option.bind_some,Option.map_some,job,ite_true]

theorem absent (ok : reflectedTree I f n i q = none) :
    encode I f n i h (some q) = some (fun _ => none) := by
  simp [encode,tagAt,ok]

end
end OwfCommit.V19ResponderProofProjection

