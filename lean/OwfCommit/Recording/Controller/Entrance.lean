import OwfCommit.Recording.Controller.Setup
import OwfCommit.Recording.Controller.Start
import OwfCommit.Recording.ResponseSampler.Mass

/-! Entry to both retained banks, at the first clock of the physical sender. -/
namespace OwfCommit.RecorderControllerEntrance

open Matrix ClassicalInteraction ProverInstruments NativeSenderOpening MeasuredProgramPlan
open ResponseSamplerMass (Starts)
open RecorderControllerSetup PublicHashKey
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  {p k t : ℕ} (pad : Operator (2^p) →ₗ[ℂ] Operator G.circuit.memory)

theorem starts (P : Plan Unit (2^p) k)
    (ok : Starts (fun A B => A = pad B) G.circuit.initial P t) :
    Starts (rel G b pad 0) (installed G b).circuit.initial P t :=
  RecorderControllerStart.starts (G.trial none) (installed G b).W G.rootRef G.rootReference
    (outer G b) (HeavyBankSize.capacity I f n (installed G b).T) G.sourceRef G.sourceReference
    (used G b 0) G.circuit.initial pad P ok

end
end OwfCommit.RecorderControllerEntrance
