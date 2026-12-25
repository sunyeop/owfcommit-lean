import V19RecordProofCommon

namespace OwfCommit.V19RecordProofFull

open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofPlacement (Installation Available)
open V19TargetProofRequest (cutoff)
open V19TargetProofSchedule (Num)
open V19RecordProofBudget (Budget)
open V19FairTapeMachine (WidthCode)
open V19ResponderProofRoutines (source precision)
open V19RoutineProofJoin (number)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)


set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {N : ℕ} (large : cutoff I f ≤ N)

def admissible (x : Domain I N) (j g k : ℕ) : Prop :=
  2*(j+2) ≤ k ∧ 2*(g+2) ≤ k ∧
  V19RecordProofLocal.Fits (source I f a large x) (precision (d := d) I q a x) k

theorem base (C : Code I) (W : WidthCode d) :
    Budget size message (admissible I f q a large) := by
  have H := (V19TargetProofCalibration.input I N C).1
  have zero := number H 0
  refine ⟨_,_,zero,zero,?_⟩
  intro j g J G _ _
  obtain ⟨k,K,h⟩ := V19TargetProofCalibration.exists_width I f q a N large C W zero J G
  refine ⟨k,K,?_⟩
  intro x m ge
  obtain ⟨_,left,right,_,ok⟩ := h x
  exact ⟨left.trans ge,right.trans ge,
    ⟨ok.stop.trans ge,ok.tape.trans ge,ok.seed.trans ge,ok.root.trans ge⟩⟩

end
end OwfCommit.V19RecordProofFull
