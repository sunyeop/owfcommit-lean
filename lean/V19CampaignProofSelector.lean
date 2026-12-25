import V19CampaignProofInput
import V19ResponderProofSelect
import V19TargetProofSchedule

/-! Decode the two genuine selector fields, including a zero-length field when the corresponding count is one. -/
namespace OwfCommit.V19CampaignProofSelector

open ClassicalInteraction V19PublicKey NativeSenderOpening V19NativeCHVCompiler
open V19PooledInverterSynthesis V19InverterValidExecution
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19StackProofCode (Word)
open V19FlowProofSpec (Family Specification)
open V19FlowProofEvents (score)
open V19UniformInverter (QuantumCode inputWord)
open V19InverterTapeTheorem (accepts success)
open Filter
open scoped Classical
open V19CampaignProofInput
open V19TargetProofSchedule (Num BitCode)
open V19RoutineProofSum (logTwo numEq)
open V19HonestProofWidth (polynomial hash_sizes)
open V19SelectorWidthCode (paddedCode)
open private OwfCommit.V19InverterValidExecution.encodeRank from V19InverterValidExecution
open private OwfCommit.V19PooledInverterSynthesis.split from V19PooledInverterSynthesis
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

variable {I : Index F} (f : FunctionFamily d) (C : V19IndexedWireHash.Code I)
    (W : V19FairTapeMachine.WidthCode d)

local notation "X" => Case I f
local notation "sec" => @Case.n _ _ I f
local notation "word" => @input _ _ I f
local notation "sched" => V19Grid.schedule I.wire f
local notation "rank₀" => OwfCommit.V19InverterValidExecution.encodeRank

theorem encoded {Y : Type} {r m : Y → ℕ} {u : Y → Word} {a : ∀ y, Fin (m y)}
    (fit : Fits r u) (M : Num r u m) (A : BitCode r u (fun y => rank₀ (a y))) :
    Num r u (fun y => (a y).val) := by
  apply numEq (V19ResponderProofSelect.rank (t := fun y => rank₀ (a y)) fit M A)
  intro y
  simp only [OwfCommit.V19InverterValidExecution.encodeRank,Equiv.apply_symm_apply]

include C W

theorem data :
    BitCode sec word (fun x => x.y) ∧ BitCode sec word (fun x => tape x) :=
  fields I f (polynomial W) (hash_sizes C).2.1 (paddedCode C.inputWidth C.outputWidth (hash_sizes C).2.1)

theorem indices : Num sec word (fun x => x.slot.1.val) ∧ Num sec word (fun x => x.slot.2.val) := by
  obtain ⟨fit,N,_⟩ := inputs I f (polynomial W) (hash_sizes C).2.1
  have A := V19TargetProofSchedule.components f C W fit N
  have B := V19TargetProofSchedule.repetitions f C W fit N
  have parts := V19PadProofInput.pieces
    (a := fun x => Nat.clog 2 ((sched).componentsPred x.n+1))
    (v := @tape _ _ I f) fit (logTwo fit B) (data f C W).2
  have eq (x : X) :
      TwoPhaseCommitment.splitTape (Nat.clog 2 ((sched).componentsPred x.n+1))
        (Nat.clog 2 ((sched).repetitionsPred x.n+1)) (tape x) = (rank₀ x.slot.1,rank₀ x.slot.2) :=
    (OwfCommit.V19PooledInverterSynthesis.split I f x.n).apply_symm_apply _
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

end OwfCommit.V19CampaignProofSelector
