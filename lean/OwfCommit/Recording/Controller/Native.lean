import OwfCommit.Recording.Controller.Pieces
import OwfCommit.Recording.Controller.Entrance
import OwfCommit.Recording.RootCircuit.Scheduled

/-! Feed the local measurement laws into the physical sender's recorded
trajectory, with the same retained-register relation at every boundary. -/
namespace OwfCommit.RecorderControllerNative

open ClassicalInteraction MeasuredProgramPlan PublicHashKey
open RecorderControllerErase RecorderControllerDriver RecorderControllerSetup
open ResponseSamplerDriver ResponseSamplerMass
open RootCircuitScheduled (factory_exact)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  {p k s m l r : ℕ} (P : Pieces G b p k s m l r) (e : Fin G.circuit.memory ↪ Fin (2^p))

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n

attribute [local irreducible] RepairOperation.ipull MeasuredProgramPlan.eval
  RootCircuitRead.live ProtocolGrid.schedule

def ready (c : Fin ((S).componentsPred n+1)) (valid : Correct G b P e c) :
    Ready (driver Q c (stages G b P)) (data Q c) (projected Q c) H :=
  RecorderControllerSetup.ready G b (slice e) (stages G b P) c (pre G b P e c valid) valid.ordinary
    fun j hj t w u i hi B =>
      factory_exact G b i t w u (W := (Q).W) (w := P.stopBits) (p := p) (k := k) (l := l) (r := r)
        P.power P.fit (P.estimate j t w u i) (P.repair j t w u i) le_rfl e
        (valid.root j hj t w u i hi) (valid.repair j hj t w u i hi) B

theorem starts (c : Fin ((S).componentsPred n+1)) (valid : Correct G b P e c)
    {time : ℕ} (init : Plan Unit (2^p) k)
    (base : Starts (fun A B => A = (slice e) B) G.circuit.initial init time) :
    Starts ((ready G b P e c valid).rel 0) (Q).circuit.initial init time :=
  RecorderControllerEntrance.starts G b (slice e) init base

end
end OwfCommit.RecorderControllerNative
