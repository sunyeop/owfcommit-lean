import OwfCommit.Recording.Construction.Input
import OwfCommit.Recording.ResponseSampler.Select
import OwfCommit.Hashing.TargetReduction.Schedule

/-! Decode the two genuine selector fields, including a zero-length field when the corresponding count is one. -/
namespace OwfCommit.RecorderConstructionSelector

open ClassicalInteraction PublicHashKey NativeSenderOpening NativeCHVCompiler
open PooledInverterSynthesis InverterValidExecution
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open StackProgramCode (Word)
open MeasuredProgramSpec (Family Specification)
open MeasuredProgramEvents (score)
open UniformInverter (QuantumCode inputWord)
open InverterTapeTheorem (accepts success)
open Filter
open scoped Classical
open RecorderConstructionInput
open TargetReductionSchedule (Num BitCode)
open WordAlgorithmSum (logTwo numEq)
open HonestImplementationWidth (polynomial hash_sizes)
open SelectorWidthCode (paddedCode)
open private OwfCommit.InverterValidExecution.encodeRank from OwfCommit.OneWayness.InverterValidExecution
open private OwfCommit.PooledInverterSynthesis.split from OwfCommit.OneWayness.PooledInverterSynthesis
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

variable {I : Index F} (f : FunctionFamily d) (C : IndexedWireHash.Code I)
    (W : FairTapeMachine.WidthCode d)

local notation "X" => Case I f
local notation "sec" => @Case.n _ _ I f
local notation "word" => @input _ _ I f
local notation "sched" => ProtocolGrid.schedule I.wire f
local notation "rank₀" => OwfCommit.InverterValidExecution.encodeRank

theorem encoded {Y : Type} {r m : Y → ℕ} {u : Y → Word} {a : ∀ y, Fin (m y)}
    (fit : Fits r u) (M : Num r u m) (A : BitCode r u (fun y => rank₀ (a y))) :
    Num r u (fun y => (a y).val) := by
  apply numEq (ResponseSamplerSelect.rank (t := fun y => rank₀ (a y)) fit M A)
  intro y
  simp only [OwfCommit.InverterValidExecution.encodeRank,Equiv.apply_symm_apply]

include C W

theorem data :
    BitCode sec word (fun x => x.y) ∧ BitCode sec word (fun x => tape x) :=
  fields I f (polynomial W) (hash_sizes C).2.1 (paddedCode C.inputWidth C.outputWidth (hash_sizes C).2.1)

theorem indices : Num sec word (fun x => x.slot.1.val) ∧ Num sec word (fun x => x.slot.2.val) := by
  obtain ⟨fit,N,_⟩ := inputs I f (polynomial W) (hash_sizes C).2.1
  have A := TargetReductionSchedule.components f C W fit N
  have B := TargetReductionSchedule.repetitions f C W fit N
  have parts := NormalizationInput.pieces
    (a := fun x => Nat.clog 2 ((sched).componentsPred x.n+1))
    (v := @tape _ _ I f) fit (logTwo fit B) (data f C W).2
  have eq (x : X) :
      TwoPhaseCommitment.splitTape (Nat.clog 2 ((sched).componentsPred x.n+1))
        (Nat.clog 2 ((sched).repetitionsPred x.n+1)) (tape x) = (rank₀ x.slot.1,rank₀ x.slot.2) :=
    (OwfCommit.PooledInverterSynthesis.split I f x.n).apply_symm_apply _
  simp only [eq] at parts
  exact ⟨encoded (a := fun x => x.slot.1) fit A parts.1,encoded (a := fun x => x.slot.2) fit B parts.2⟩

theorem extract {Y : Type} {r : Y → ℕ} {u : Y → Word} (a : Y → X) (H : Fits r u)
    (N : Num r u (fun y => (a y).n)) (V : Computes r u (fun y => input (a y))) :
    BitCode r u (fun y => (a y).y) ∧ Num r u (fun y => (a y).slot.1.val) ∧
      Num r u (fun y => (a y).slot.2.val) := by
  have small := size H N
  obtain ⟨A,B⟩ := indices f C W
  exact ⟨V.compose (f := a) (data f C W).1 small,V.compose (f := a) A small,V.compose (f := a) B small⟩

end

end OwfCommit.RecorderConstructionSelector
