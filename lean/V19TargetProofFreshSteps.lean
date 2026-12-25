import V19TargetProofFreshCycle

/-! An interior clock tick addresses one independent cycle or the final estimate. A completed transcript recovers each recorded value from exactly its own time slice. -/
namespace OwfCommit.V19TargetProofFreshSteps

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable
open V19HonestProofBits (width)
open V19TargetProofSchedule (Num BitCode)
open V19RecordProofCodec (cell)
open V19FairTapeMachine (append append_cells)
open V19FlowProofSpec (record)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofLocal (bind constant)
open V19FreshProofPlan (steps stopped pick)
open V19GaugeProof (Run)
open V19FreshProofRead (singleCycle)
open RecorderInstrument (History)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {A E : Type}
    (C : Plan (E × Option A) d k) (c : ℕ) (L : Plan E d k)

theorem during (j i : ℕ) (h : List (Bits k))
    (ij : i < j) (lo : i*c ≤ h.length) (hi : h.length < (i+1)*c) :
    (steps C c L j).word h = C.word (h.drop (i*c)) := by
  induction j generalizing i h with
  | zero => omega
  | succ j ih =>
    change (if h.length < c then C.word h else (steps C c L j).word (h.drop c)) = _
    cases i with
    | zero =>
      have h₀ : h.length < c := by simpa using hi
      rw [ite_eq_left h₀,Nat.zero_mul,List.drop_zero]
    | succ i =>
      rw [Nat.succ_mul] at lo hi
      have ge : ¬ h.length < c := by omega
      rw [ite_eq_right ge]
      rw [ih i (h.drop c) (by omega) (by rw [List.length_drop]; omega)
            (by rw [List.length_drop]; omega),List.drop_drop,Nat.succ_mul,Nat.add_comm c]

theorem finalTick (j : ℕ) (h : List (Bits k)) (lo : j*c ≤ h.length) :
    (steps C c L j).word h = L.word (h.drop (j*c)) := by
  induction j generalizing h with
  | zero => simp only [steps,V19ResponderProofLocal.map,Nat.zero_mul,List.drop_zero]
  | succ j ih =>
    rw [Nat.succ_mul] at lo
    have ge : ¬ h.length < c := by omega
    change (if h.length < c then C.word h else (steps C c L j).word (h.drop c)) = _
    rw [ite_eq_right ge]
    rw [ih (h.drop c) (by rw [List.length_drop]; omega),List.drop_drop,
      Nat.succ_mul,Nat.add_comm c]

theorem recorded (j : ℕ) (h : List (Bits k)) (i : Fin j) :
    History.record j ((steps C c L j).output h).1 i =
      C.output ((h.drop (i.val*c)).take c) := by
  induction j generalizing h with
  | zero => exact i.elim0
  | succ j ih =>
    cases i using Fin.cases with
    | zero =>
      change C.output (h.take c) = _
      rw [Fin.val_zero,Nat.zero_mul,List.drop_zero]
    | succ i =>
      change History.record j ((steps C c L j).output (h.drop c)).1 i = _
      rw [ih,List.drop_drop,Fin.val_succ,Nat.succ_mul,Nat.add_comm c]

end
end OwfCommit.V19TargetProofFreshSteps
