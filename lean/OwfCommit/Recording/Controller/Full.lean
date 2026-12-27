import OwfCommit.Recording.Controller.Base
import OwfCommit.Recording.Controller.Build
import OwfCommit.Recording.Controller.Check
import OwfCommit.Recording.Controller.Law

/-!
# A common allocation for the recorder implementation

For sufficiently large cutoffs, combine the bounds for both instrument families before
choosing register widths. Each admissible choice of computable widths then gives a uniform
implementation with those exact widths.
-/
namespace OwfCommit.RecorderControllerFull

open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerPlacement (Installation Available)
open TargetReductionRequest (cutoff)
open TargetReductionSchedule (Num)
open RecorderControllerBudget (Budget)
open FairTapeMachine (WidthCode)
open ResponseSamplerRoutines (source precision)
open WordAlgorithmJoin (plus number)
open WordAlgorithmMul (times)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)


set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule


open TargetReductionRequest (normal)
open RecorderControllerData (limit ready stages)
open RecorderControllerProgram (Allocation)
open LengthNormalization (Secure)

theorem common (hf : Secure f) (C : Code I) (W : WidthCode d) :
    Common I f q a := by
  obtain ⟨N,next⟩ := RecorderControllerDomain.domain I f q a hf C W
  refine ⟨N,?_⟩
  intro M ge
  obtain ⟨large,L,Z,cap⟩ := next M ge
  obtain ⟨H,V⟩ := TargetReductionCalibration.input I M C
  have nrm := fun x : Domain I M => normal I f _ (large.trans x.property)
  have Q := TargetReductionInputs.data I f q a C W H V
  have U := TargetReductionWidthsPublic.widths I f q a C W H V
  have cap₀ : Num size message (limit I L) :=
    times H (number H 3) (plus H cap.cap (number H 1))
  obtain ⟨A,v,w,P,T,E,D⟩ :=
    RecorderControllerPhysical.material I f q a size nrm (limit I L) hf C W H V V cap₀
  obtain ⟨B⟩ := RecorderControllerData.build I f q a large L hf C W cap
  have primary := RecorderControllerProgram.budget A E H V
  have secondary := RecorderControllerProgram.budget B.instruments B.generated H V
  have all := ((base I f q a large C W).join primary H).join secondary H
  refine ⟨large,_,all,?_⟩
  intro j g k floor J G K valid room
  have fit : Allocation A j g k :=
    ⟨fun x => (valid x).1.2,fun x => (valid x).1.1.1,fun x => (valid x).1.1.2.1⟩
  have fit' : Allocation B.instruments j g k :=
    ⟨fun x => (valid x).2,fit.left,fit.right⟩
  let R : ready I f q a large L j g k :=
    RecorderControllerPhysical.service I f q a size nrm (limit I L) P T E D cap₀
      U.precision Q.width U.pairs J G K fit
  refine ⟨RecorderControllerPlacement.install I f q a large H J G room
    (fun x => (valid x).1.1.2.2) cap.cover
    (stages I f q a large L B fit' R)
    (RecorderControllerData.laws I f q a large L B fit' R)
    (RecorderControllerData.uniform I f q a large L B fit' R C W cap.cap J G K),rfl,rfl,rfl⟩

theorem physical (hf : Secure f) (C : Code I) (W : WidthCode d) :
    Available I f q a :=
  available I f q a C (common I f q a hf C W)

end
end OwfCommit.RecorderControllerFull
