import V19EarlyProof
import V19EarlyProofLive



namespace OwfCommit.V19EarlyProofInstall

open ClassicalInteraction
open V19PublicKey (Index)
open V19ResponderProofFlow (size message)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19TargetProofSchedule (Num)
open V19TargetProofRequest (cutoff normal)
open V19ResponderProofData (Access Serves)
open V19PooledInverterInstrument (Component Repetition)
open V19StackProofCode (Word)
open V19PublicTheorem (protocol)
open V19ResponderProofRoutines (Domain source precision memory embedding)
open V19IndexedWireHash (Code)
open V19PadProofNormalize (Secure)
open V19FairTapeMachine (WidthCode)
open V19ResponderProofPlacement (Installation)
open V19ResponderProofResolve (device)
open V19ResponderProofAllowance (Enough)
open V19RecordProofNative (slice)
open V19ResponderProofMachine (machine span)
open V19RecordProofDriver (driver)
open V19RoutineProofJoin (number plus)
open V19RoutineProofMul (times)
open V19RoutineProofSum (logTwo)
open V19RecordProofSetup (rel)
open V19CampaignProofDraw (Mixtures Draw)
open V19ResponderProofLink (Live)
open V19FlowProofPlan (Plan Bounded)
open V19TailProofCode (point Point)
open V19CHVPrefixExecution (Pick)
open V19ProtectedMiss (sitesAt)
open V19MarkedDecomposition (componentCopies)
open V19SelectedSourceIH (copyStart)
open V19CampaignProofPrefix (beginRun)
open V19CampaignProofHistory (run ticks)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open scoped Classical
open V19EarlyProof (saved)
open V19ResponderProofOption (encode)
open V19PickProofCodec (save)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N)

local notation "S" => V19Grid.schedule I.wire f
local notation "P" => protocol I.wire f
local notation "G" => source I f a large
local notation "Q" => device I f q a large
local notation "prec" => precision (d := d) I q a
local notation "X" => (fun x : Domain I N => (((G x).setup (prec x)).input (prec x)).native)
local notation "nrm" => (fun x : Domain I N => normal I f (size x) (large.trans x.property))

variable {I f q a large} {hf : Secure f} {C : Code I} {W : WidthCode d}
    {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x))

    {Y : Type} {r : Y → ℕ} {u : Y → Word}
    (p : Y → Domain I N) (c : ∀ y, Component I f (size (p y)))
    (j : ∀ y, Repetition I f (size (p y)))
    (G₀ : Access size message r u p)
    (C₀ : Num r u (fun y => (c y).val)) (J₀ : Num r u (fun y => (j y).val))

include G₀

theorem pick_serves (C : Code I) (W : WidthCode d) :
    Serves r u (fun y => pick U (p y)) (fun _ => 4) (fun _ => encode save) := by
  have D := V19TargetProofCalibration.data I f q a N large C W U.left U.right
  have N₀ := G₀.get (V19ResponderProofResolve.input C N).2.1
  exact V19PickProofEndpoint.serves G₀.fit (G₀.get D.memory) (G₀.get U.width)
    (G₀.get D.stops) (V19JobProofEndpoint.sites C W f G₀.fit N₀) (G₀.get D.padded)
    (fun y => stop I f q a large (p y)) (fun y => slot I f q a large (p y))

include C₀ J₀

theorem duration_code : Num r u (fun y => duration U B (p y) (c y) (j y)) := by
  have H := V19ResponderProofPhysicalController.controller U B p c G₀ C₀
  exact V19EarlyProof.duration_code (I := I) (f := f)
    (n := fun y => size (p y)) (k := fun y => U.k (p y)) (h := fun y => nrm (p y))
    (sign := fun _ => a.orientation) (a := fun _ => a.bindingExponent) (b := fun y => prec (p y))
    (left := fun y => U.j (p y)) (right := fun y => U.g (p y)) (c := c) (j := j)
    P a.sender C W H C₀ J₀

theorem serves :
    Serves r u (fun y => plan U B (p y) (c y) (j y))
      (fun y => duration U B (p y) (c y) (j y)) (fun _ => encode (saved save point)) := by
  have H := V19ResponderProofPhysicalController.controller U B p c G₀ C₀
  exact V19EarlyProof.serves (I := I) (f := f)
    (n := fun y => size (p y)) (k := fun y => U.k (p y)) (h := fun y => nrm (p y))
    (sign := fun _ => a.orientation) (a := fun _ => a.bindingExponent) (b := fun y => prec (p y))
    (left := fun y => U.j (p y)) (right := fun y => U.g (p y)) (c := c) (j := j)
    (U := fun y => pick U (p y))
    P a.sender hf C W H (G₀.get U.left) (G₀.get U.right) C₀ J₀
    (pick_serves U p G₀ C W)

end
end OwfCommit.V19EarlyProofInstall
