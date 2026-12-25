import V19RecordProofBase
import V19RecordProofBuild
import V19RecordProofCheck
import V19RecordProofLaw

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
open V19RoutineProofJoin (plus number)
open V19RoutineProofMul (times)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)


set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule


open V19TargetProofRequest (normal)
open V19RecordProofData (limit ready stages)
open V19RecordProofProgram (Allocation)
open V19PadProofNormalize (Secure)

theorem common (hf : Secure f) (C : Code I) (W : WidthCode d) :
    Common I f q a := by
  obtain ⟨N,next⟩ := V19RecordProofDomain.domain I f q a hf C W
  refine ⟨N,?_⟩
  intro M ge
  obtain ⟨large,L,Z,cap⟩ := next M ge
  obtain ⟨H,V⟩ := V19TargetProofCalibration.input I M C
  have nrm := fun x : Domain I M => normal I f _ (large.trans x.property)
  have Q := V19TargetProofInputs.data I f q a C W H V
  have U := V19TargetProofWidthsPublic.widths I f q a C W H V
  have cap₀ : Num size message (limit I L) :=
    times H (number H 3) (plus H cap.cap (number H 1))
  obtain ⟨A,v,w,P,T,E,D⟩ :=
    V19RecordProofPhysical.material I f q a size nrm (limit I L) hf C W H V V cap₀
  obtain ⟨B⟩ := V19RecordProofData.build I f q a large L hf C W cap
  have primary := V19RecordProofProgram.budget A E H V
  have secondary := V19RecordProofProgram.budget B.instruments B.generated H V
  have all := ((base I f q a large C W).join primary H).join secondary H
  refine ⟨large,_,all,?_⟩
  intro j g k floor J G K valid room
  have fit : Allocation A j g k :=
    ⟨fun x => (valid x).1.2,fun x => (valid x).1.1.1,fun x => (valid x).1.1.2.1⟩
  have fit' : Allocation B.instruments j g k :=
    ⟨fun x => (valid x).2,fit.left,fit.right⟩
  let R : ready I f q a large L j g k :=
    V19RecordProofPhysical.service I f q a size nrm (limit I L) P T E D cap₀
      U.precision Q.width U.pairs J G K fit
  refine ⟨V19RecordProofPlacement.install I f q a large H J G room
    (fun x => (valid x).1.1.2.2) cap.cover
    (stages I f q a large L B fit' R)
    (V19RecordProofData.laws I f q a large L B fit' R)
    (V19RecordProofData.uniform I f q a large L B fit' R C W cap.cap J G K),rfl,rfl,rfl⟩

theorem physical (hf : Secure f) (C : Code I) (W : WidthCode d) :
    Available I f q a :=
  available I f q a C (common I f q a hf C W)

end
end OwfCommit.V19RecordProofFull
