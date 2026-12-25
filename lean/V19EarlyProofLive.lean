import V19EarlyProofInstall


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
open private OwfCommit.V19CHVSourceInput.choiceFintype from V19CHVSourceInput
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
    (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "i₀" => componentCopies S (size x) c j
local notation "M" => span U x
local notation "D₀" => driver (Q x) c (machine U B x).operations
local notation "e" => embedding I f a large x (U.j x) (U.g x)


local notation "pad" => slice (e)
local notation "relation" => rel (G x) (prec x) pad
local notation "clock" => copyStart I.wire f (size x) i₀

theorem mixtures (l : ℕ) : Mixtures (relation l) := by
  unfold rel
  exact V19CampaignProofSelection.preserved _ _ _ _ _

local instance : Fintype (Pick (X x)) :=
  OwfCommit.V19CHVSourceInput.choiceFintype _ _ _

theorem draw (cap : cost I f q a large x ≤ U.k x) :
    Draw (relation 0) (pick U x) 4 (V19CampaignProofChoice.picker (X x)) := by
  unfold V19CampaignProofChoice.picker
  have pos : Nat.clog 2 (Q x).T ≤ U.k x := by unfold cost at cap; omega
  have tape : (Q x).T * Nat.clog 2 (Q x).padded ≤ U.k x := by unfold cost at cap; omega
  exact V19PickProofPlan.draw (mixtures U x 0) (stop I f q a large x)
    (slot I f q a large x) pos tape

theorem live (cap : cost I f q a large x ≤ U.k x) :
    Live (relation 0) (relation clock) id (plan U B x c j) (duration U B x c j)
      (beginRun (X x) c j) := by
  obtain ⟨label,coins,_⟩ := room U x c j cap
  let valid := V19RecordProofRestricted.ready I f (size x) (nrm x) a.orientation
    a.bindingExponent P a.sender (prec x) (U.j x) (U.g x) (B x).gates (U.machines x) c
    (U.operational x c)
  have before : Live (relation 0) (relation clock) id (run (X x) c j D₀)
      (ticks (X x) c j D₀) (V19CampaignProofChoice.prior (X x) c j) :=
    V19CampaignProofHistory.live (X x) c j D₀ valid (mixtures U x 0) coins
  exact V19CampaignProofChoice.live (X x) c j (U := pick U x)
    (B := jobs U x c j) (draw U x cap) before
    (fun p z => V19BeforeProof.jobsAt a.sender I f (size x) (nrm x) a.orientation
      a.bindingExponent P (prec x) (U.k x) (U.j x) (U.g x) c j p z (B x).gates label)
    (V19RecordProofSetup.zero (G x) (prec x) pad 0)
    (V19RecordProofSetup.zero (G x) (prec x) pad clock)

end
end OwfCommit.V19EarlyProofInstall
