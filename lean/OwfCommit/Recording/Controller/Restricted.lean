import OwfCommit.Recording.Controller.Padded
import OwfCommit.Recording.Controller.Boundaries

/-! Prefix preparation and trajectory laws on the common slot register. -/
namespace OwfCommit.RecorderControllerRestricted

open RecorderControllerPadded (embed setup operations pieces starts)

open RecorderControllerConcrete (parameters)
open MeasuredProgramExtend (extend)
open TrialWireValid (start size)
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

local notation "G" => parameters I f n h sign a P A
local notation "S" => ProtocolGrid.schedule I.wire f

variable (b j g : ℕ) {k s l r : ℕ} (bound : A.gates.fuel n ≤ k)
  (U : Routines (parameters I f n h sign a P A) b (width A n+j+2+(g+2)) k s l r)


open RecorderControllerErase ResponseSamplerDriver

local notation "e" => embed I f n h sign a P A j g
local notation "Q" => installed G b
local notation "O" => operations I f n h sign a P A b j g bound U
local notation "H" => (PublicTheorem.protocol I.wire f).rounds n

private theorem reported (j₀ k : ℕ) (t : Transcript) (u : Message)
    (h₀ : List (Bits k)) (y : Message × Message)
    (seen : (SenderCircuitPlan.send A n k j₀ t u).output h₀ = some y) :
    ∃ o, ((interpreter.circuit P A n).send j₀ t u).report o = some y := by
  rw [SenderCircuitPlan.reported A n k P j₀ t u h₀] at seen
  exact ⟨_,seen⟩

def ready (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    ResponseSamplerReach.Ready (driver Q c O) (data Q c) (projected Q c)
      S n (ExchangeGrammar.rule I.wire f) H :=
  complete G b (pieces I f n h sign a P A b j g bound U) e c ok
    (fun a₀ _ t u => RecorderControllerAdapt.live e
      (MeasuredProgramExtend.eval_extend j g (SenderCircuitPlan.send A n k a₀ t u) 1)
      (SenderCircuitLaw.live P A n k bound a₀ t u))
    (fun j₀ _ t u v y _ => reported n P A j₀ k t u v y)

theorem seed (c : Fin ((S).componentsPred n+1)) (ok : Operational G b e U c) :
    Starts ((ready I f n h sign a P A b j g bound U c ok).rel 0) (Q).circuit.initial
      (setup n A j g k) 1 :=
  starts I f n h sign a P A b j g (k := k)

end
end OwfCommit.RecorderControllerRestricted
