import V19EarlyProofLength
import V19ResponderProofPhysicalController
import V19CampaignProofSelection
import V19PickProofEndpoint
import V19TargetProofCalibration






/-! Install the sampler and prefix program on the same padded device
as the recorder. The four extra capacity requirements can be computed
before any register widths are selected. -/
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

def cost (x : Domain I N) :=
  ((output (size x) 0 + pivots (size x) (d (size x))) +
    (S).copies.count (size x) * (S).copies.receiverWidth (size x)) +
    (Nat.clog 2 (Q x).T + (Q x).T * Nat.clog 2 (Q x).padded)

theorem cost_code (C : Code I) (W : WidthCode d) : Num size message (cost I f q a large) := by
  obtain ⟨H,L,_⟩ := V19ResponderProofResolve.input C N
  have D := V19TargetProofCalibration.data I f q a N large C W L L
  have cal := V19HonestProofPrograms.build f C W H L
  have piv := V19TagProof.pivots_code H L (V19RoutineProofWidth.invoke W H L)
  exact plus H (plus H (plus H (V19HonestProofCompute.out H L (number H 0)) piv)
    (times H cal.count cal.recvWidth))
    (plus H (logTwo H D.stops) (times H D.stops (logTwo H D.padded)))

variable {I f q a large} {hf : Secure f} {C : Code I} {W : WidthCode d}
    {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x))
    (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "i₀" => componentCopies S (size x) c j
local notation "M" => span U x
local notation "D₀" => driver (Q x) c (machine U B x).operations
local notation "e" => embedding I f a large x (U.j x) (U.g x)

theorem stop (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (large : cutoff I f ≤ N) (x : Domain I N) :
    2 ^ Nat.clog 2 (device I f q a large x).T = (device I f q a large x).T :=
  V19MotionProof.stop_power I f (size x) a.bindingExponent

theorem slot (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (large : cutoff I f ≤ N) (x : Domain I N) :
    2 ^ Nat.clog 2 (device I f q a large x).padded = (device I f q a large x).padded :=
  V19MotionProof.slot_power I f (size x)

def pick : Plan (Option (Pick (X x))) (2^M) (U.k x) :=
  V19PickProofPlan.plan M (U.k x) (sitesAt I f (size x))
    (stop I f q a large x) (slot I f q a large x)

def jobs (p : Pick (X x)) (z : Point) :=
  V19BeforeProof.pre a.sender I f (size x) (U.k x) (U.j x) (U.g x) i₀ p.site z

def plan := V19CampaignProofChoice.first (X x) (pick U x)
  (run (X x) c j D₀) (ticks (X x) c j D₀) (jobs U x c j)

def duration := 4 + (ticks (X x) c j D₀ + V19BeforeProof.ticks I f (size x))

theorem first_length {t : ℕ} (traffic : V19HonestProofTraffic.Width
      (V19Abort.rule I.wire f) (size x) t)
    (hist : List (Bits (U.k x))) {z : Pick (X x)} {s : Point}
    (out : (plan U B x c j).output hist = some (z,s)) :
    (point s).length ≤ V19BeforeProof.limit a.sender I f (size x)
      (V19EarlyProof.initialBound a.sender I f (size x) t) :=
  V19EarlyProof.first_length a.sender I f (size x) (nrm x) a.orientation
    a.bindingExponent P (prec x) (U.j x) (U.g x) (B x).gates (U.machines x)
    c j (pick U x) traffic hist out

theorem room (cap : cost I f q a large x ≤ U.k x) :
    (output (size x) 0 + pivots (size x) (d (size x)) ≤ U.k x) ∧
    (V19CoinProofEarlier.width I f (size x) i₀ ≤ U.k x) ∧
    (Nat.clog 2 (Q x).T ≤ U.k x) ∧
    ((Q x).T * Nat.clog 2 (Q x).padded ≤ U.k x) := by
  have used := Nat.mul_le_mul_right ((S).copies.receiverWidth (size x)) (i₀).isLt.le
  unfold cost at cap
  unfold V19CoinProofEarlier.width
  exact ⟨by omega,used.trans (by omega),by omega,by omega⟩

theorem bounded (cap : cost I f q a large x ≤ U.k x) :
    Bounded (plan U B x c j) (duration U B x c j) := by
  obtain ⟨label,coins,position,tape⟩ := room U x c j cap
  obtain ⟨b,H,_⟩ := (B x).final
  exact V19CampaignProofChoice.bounded (X x)
    (V19PickProofPlan.bounded M _ (stop I f q a large x) (slot I f q a large x) position tape)
    (V19CampaignProofHistory.bounded (X x) c j D₀ (V19ResponderProofMachine.safe U B x c H) coins)
    (fun p s => V19BeforeProof.bounded a.sender I f (size x) (U.k x) (U.j x) (U.g x)
      i₀ p.site s (B x).gates label)

end
end OwfCommit.V19EarlyProofInstall
