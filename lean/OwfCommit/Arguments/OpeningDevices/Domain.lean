import OwfCommit.Arguments.OpeningDevices.DomainLast
import OwfCommit.Arguments.OpeningDevices.DomainLift
import OwfCommit.Arguments.OpeningDevices.Result

/-! One public-domain budget covers every component, repetition, target and transcript. -/
namespace OwfCommit.OpeningDeviceDomain

open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (interpreter)
open UniformCollisionRegistration (Request)
open TargetReductionRequest (cutoff)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerFlow (size message)
open TargetReductionSchedule (Num)
open OpeningDeviceDomainApply (org data)
open OpeningDeviceDomainAPI (Ready)
open LengthNormalization (Secure)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) {N : ℕ} (large : cutoff I f ≤ N)
    (hf : Secure f) (C : Code I) (W : WidthCode d) {z : Domain I N → ℕ}

include hf C W

theorem ready (Z : Num size message z) : Ready I f q a large z := by
  apply OpeningDeviceDomainLift.reduce I f q a large C W Z
  intro M v H small
  exact OpeningDevice.prepare I f q a (org I f q a large (M := M))
    (data I f q a large) hf C W H small

end
end OwfCommit.OpeningDeviceDomain
