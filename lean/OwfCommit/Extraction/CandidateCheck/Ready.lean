import OwfCommit.Extraction.CandidateCheck.ReadyOps
import OwfCommit.Extraction.CandidateCheck.ReadyBridge

/-! Specialize the ready terminal via equality of its operations,
leaving all physical dimensions and the decoded opening unchanged. -/

namespace OwfCommit.CandidateCheckReady
open CandidateCheck
open HeavySlotRotation HeavyHistoryWorkspace RetainedWorkspace
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open RecorderControllerSetup RecorderControllerNative PublicHashKey
open OperationalPooledCHV NativeIHSource InteractiveHashing

attribute [local irreducible] ProtocolGrid.schedule

open ResponseSamplerEmbed (route)
open CHVSharedTerminal (checkedProgram)
attribute [local irreducible] ResponseSamplerEmbed.route CHVSharedTerminal.checkedProgram

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Bank" => HeavyBankSize.capacity I f n (Q).T

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (q : CHVWireOracle.Coordinate (installed G b).circuit)

local notation "P" => OperationalPooledCHV.program X c j ctx
local notation "i" => (MarkedDecomposition.componentCopies S n c j)
local notation "J" => RecorderControllerNative.trial G b i q.1 q.2
local notation "E" => ((X).estimate i q.1 q.2)
local notation "T" => checkedSlot G b c j ctx θ p τ q
local notation "R₁" => cyclic J Bank G.sourceRef T E

local instance : Nonempty (Fin (2^TreeSourceExtraction.fingerprintBits (d n) b)) :=
  ⟨⟨0,by positivity⟩⟩

theorem endpoint_eq (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n))) :
    endpoint G b c j ctx θ p τ q target =
      route (checkedProgram R₁ p.site (fun z => decide (lookupIndex (P).index τ z = target))
        true p.schedule p.slots.1 p.slots.2)
        (Option.map fun y => localWitness G b c j p q (focus J Bank G.sourceRef y.2.2)) := by
  exact CandidateCheckReadyBridge.bridge G b c j ctx θ p τ q
    (CandidateCheckReadyOps.operations G b c j ctx θ p τ q)
    (CandidateCheckReadyOps.alive G b c j ctx θ p τ q)
    (CandidateCheckReadyOps.witness G b c j p q) target

end
end OwfCommit.CandidateCheckReady
