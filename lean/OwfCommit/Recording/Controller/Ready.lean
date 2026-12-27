import OwfCommit.Recording.Controller.Concrete
import OwfCommit.Recording.Controller.Native

/-! The trajectory laws for the registered sender. The local hypotheses
are precisely the observable laws of its four gauge operations. -/
namespace OwfCommit.RecorderControllerConcrete

open ClassicalInteraction NativeSenderOpening ProverInstruments PublicHashKey
open MeasuredProgramPlan RecorderControllerSetup RecorderControllerNative RecorderControllerDriver
open ResponseSamplerMass SenderCircuitPlan
open TrialSubspace (Run)
open SenderMachine (width memory interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
  (P : BitProtocol) (A : SenderMachine.Program)

open RecorderControllerErase ResponseSamplerDriver

local notation "G" => parameters I f n h sign a P A
local notation "S" => ProtocolGrid.schedule I.wire f

variable (b : ℕ) {k s l r : ℕ} (bound : A.gates.fuel n ≤ k)
  (U : Routines (parameters I f n h sign a P A) b (width A n) k s l r)

local notation "e" => embed I f n h sign a P A
local notation "Q" => installed G b
local notation "O" => operations I f n h sign a P A b bound U
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n

def ready (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Ready (driver Q c O) (data Q c) (projected Q c) H :=
  RecorderControllerNative.ready G b (pieces I f n h sign a P A b bound U) e c
    (valid I f n h sign a P A b bound U c ok)

theorem seed (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Starts ((ready I f n h sign a P A b bound U c ok).rel 0) (Q).circuit.initial
      (SenderCircuitPlan.initial A n k) 1 :=
  starts I f n h sign a P A b (k := k)

end
end OwfCommit.RecorderControllerConcrete
