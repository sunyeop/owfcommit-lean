import OwfCommit.Recording.Controller.Common

/-!
# A common register width for the recorder

Any two auxiliary widths computable in polynomial time admit a common width computable in
polynomial time. This width and all larger ones also fit the stopping index, selection tape,
fingerprint seed and root index.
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
open WordAlgorithmJoin (number)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)


set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {N : ℕ} (large : cutoff I f ≤ N)

def admissible (x : Domain I N) (j g k : ℕ) : Prop :=
  2*(j+2) ≤ k ∧ 2*(g+2) ≤ k ∧
  RecorderControllerLocal.Fits (source I f a large x) (precision (d := d) I q a x) k

theorem base (C : Code I) (W : WidthCode d) :
    Budget size message (admissible I f q a large) := by
  have H := (TargetReductionCalibration.input I N C).1
  have zero := number H 0
  refine ⟨_,_,zero,zero,?_⟩
  intro j g J G _ _
  obtain ⟨k,K,h⟩ := TargetReductionCalibration.exists_width I f q a N large C W zero J G
  refine ⟨k,K,?_⟩
  intro x m ge
  obtain ⟨_,left,right,_,ok⟩ := h x
  exact ⟨left.trans ge,right.trans ge,
    ⟨ok.stop.trans ge,ok.tape.trans ge,ok.seed.trans ge,ok.root.trans ge⟩⟩

end
end OwfCommit.RecorderControllerFull
