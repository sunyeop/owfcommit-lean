import OwfCommit.Extraction.CandidateCheck.Wire
import OwfCommit.Extraction.CandidateCheck.Terminal

/-! Specialize the ready terminal via equality of its operations,
leaving all physical dimensions and the decoded opening unchanged. -/

namespace OwfCommit.CandidateCheckReadyBridge
open CandidateCheck
open HeavySlotRotation HeavyHistoryWorkspace RetainedWorkspace
open private OwfCommit.CHVJointOracle.readyOperations from OwfCommit.Extraction.CHV.JointOracle
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open RecorderControllerSetup RecorderControllerNative PublicHashKey
open OperationalPooledCHV NativeIHSource InteractiveHashing
open HeavyValidOpenings
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut

attribute [local irreducible] ProtocolGrid.schedule

open ResponseSamplerEmbed (route)
open CHVSharedTerminal (checkedProgram)
open SourceStopExecution.Recorder (Operations)
attribute [local irreducible] HeavyHistoryWorkspace.cyclic
  OwfCommit.CHVJointOracle.readyOperations ResponseSamplerEmbed.route CHVSharedTerminal.checkedProgram

theorem route_eq {α Image : Type} {sites padded d estimates seeds indices fingerprints T : ℕ}
    [Nonempty (Fin seeds)]
    {R S : Operations sites padded d estimates seeds indices fingerprints Image}
    (h : R = S) (site : Fin sites) (target : Fin indices → Bool)
    {on : Bool} (ok : on = true) (tape : Fin T → Fin padded) (i j : Fin T)
    (x y : Fin d → α) (e : ∀ z, x z = y z) :
    route (checkedProgram R site target on tape i j) (Option.map fun a => x a.2.2) =
      route (checkedProgram S site target true tape i j) (Option.map fun a => y a.2.2) := by
  rw [h,ok,funext e]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "N" => (Q).circuit
local notation "Bank" => HeavyBankSize.capacity I f n (Q).T
local notation "Sites" => ProtectedMiss.sitesAt I f n
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Fp" => (TreeSourceExtraction.fingerprints (d n) b)
local notation "w" => ThresholdParameters.output n 0
local notation "rows" => TreeSourceExtraction.pivots n (d n)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (q : CHVWireOracle.Coordinate (installed G b).circuit)

local notation "P" => OperationalPooledCHV.program X c j ctx
local notation "i" => (MarkedDecomposition.componentCopies S n c j)
local notation "J" => RecorderControllerNative.trial G b i q.1 q.2
local notation "L" => RecorderControllerNative.slot G b i q.1 q.2
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f N n h
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "B" => (CHVWireOracle.ready X c j ctx θ p τ ⟨q.1,q.2,(N).initial,(D₀).initial⟩)
local instance : Nonempty (Fin (Fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < Seeds; positivity⟩⟩

local notation "E" => ((X).estimate i q.1 q.2)
local notation "T" => checkedSlot G b c j ctx θ p τ q
local notation "R₀" => OwfCommit.CHVJointOracle.readyOperations P (θ,p) τ B
local notation "R₁" => cyclic J Bank G.sourceRef T E

local instance : NeZero (HeavyBankSize.capacity I f n (installed G b).T) :=
  ⟨Nat.succ_ne_zero _⟩

local instance : Nonempty (Fin (2^TreeSourceExtraction.fingerprintBits (d n) b)) :=
  ⟨⟨0,by positivity⟩⟩

theorem bridge
    (coincide : R₀ = R₁)
    (on : (B).start.alive = true)
    (read : ∀ z : Fin (N).memory,
      (CHVNativeWitness.basisWitness X i q.1 q.2 p.site z).val =
        localWitness G b c j p q (focus J Bank G.sourceRef z))
    (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n))) :
    endpoint G b c j ctx θ p τ q target =
      route (checkedProgram R₁ p.site (fun z => decide (lookupIndex (P).index τ z = target))
        true p.schedule p.slots.1 p.slots.2)
        (Option.map fun y => localWitness G b c j p q (focus J Bank G.sourceRef y.2.2)) := by
  exact route_eq coincide
    p.site (fun z => decide (lookupIndex (P).index τ z = target))
    on p.schedule p.slots.1 p.slots.2
    (fun z => (CHVNativeWitness.basisWitness X i q.1 q.2 p.site z).val)
    (fun z => localWitness G b c j p q (focus J Bank G.sourceRef z))
    read

end
end OwfCommit.CandidateCheckReadyBridge
