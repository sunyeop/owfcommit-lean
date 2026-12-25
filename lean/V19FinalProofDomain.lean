import V19FinalProofDomainLast
import V19FinalProofDomainLift
import V19FinalProofResult

/-! One public-domain budget covers every component, repetition, target and transcript. -/
namespace OwfCommit.V19FinalProofDomain

open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (interpreter)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofFlow (size message)
open V19TargetProofSchedule (Num)
open V19FinalProofDomainApply (org data)
open V19FinalProofDomainAPI (Ready)
open V19PadProofNormalize (Secure)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) {N : ℕ} (large : cutoff I f ≤ N)
    (hf : Secure f) (C : Code I) (W : WidthCode d) {z : Domain I N → ℕ}

include hf C W

theorem ready (Z : Num size message z) : Ready I f q a large z := by
  apply V19FinalProofDomainLift.reduce I f q a large C W Z
  intro M v H small
  exact V19FinalProof.prepare I f q a (org I f q a large (M := M))
    (data I f q a large) hf C W H small

end
end OwfCommit.V19FinalProofDomain

