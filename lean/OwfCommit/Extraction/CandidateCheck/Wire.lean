import OwfCommit.Recording.Controller.Routines
import OwfCommit.Extraction.CandidateCheck.Last
import OwfCommit.Extraction.CHV.NativeWitness

/-! The actual post-IH local verification uses the completed row's
wire, its lookup seed, and the same decoded witness at both endpoints. -/

namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open RecorderControllerSetup RecorderControllerNative PublicHashKey
open OperationalPooledCHV NativeIHSource InteractiveHashing
open HeavyValidOpenings
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut

attribute [local irreducible] ProtocolGrid.schedule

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

def checkedSlot : SourceStopExecution.Recorder.Operations Sites (Q).padded (localDim J)
    (Q).estimates Seeds (ProtectedMiss.indicesAt n) (2^b) (Bits (d n)) :=
  { (L) with
    accepted := fun z => (L).accepted z && checkSource (P).format θ (P).index τ
      ((L).index p.site z) ((P).format.labelSeed θ
        (lookupIndex (P).index τ ((L).index p.site z))) ((L).image p.site z)
    heavy := fun site z =>
      if site = p.site then (P).format.compatible θ (lookupIndex (P).index τ z) else (L).heavy site z
    fingerprint := (P).format.fingerprint θ }

def localWitness (z : Fin (localDim J)) : Bits n :=
  (OwfCommit.HeavyValidOpenings.valueAt I f n (basisOpened I f n J id z) p.site).2

theorem room_full (step : ℕ) (lt : step < (PublicTheorem.protocol I.wire f).rounds n) :
    used G b step + (Q).T ≤ Bank := by
  have t : used G b step + (Q).T ≤ (step+1)*(Q).T := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left step (Nat.sub_le _ _)) le_rfl
  exact t.trans ((Nat.mul_le_mul_right _ lt).trans (Nat.le_succ _))

variable (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n)))

def endpoint :=
  ResponseSamplerEmbed.route
    (CHVSharedTerminal.readyChecked P (θ,p) τ B target)
    (Option.map fun y => (CHVNativeWitness.basisWitness X i q.1 q.2 p.site y.2.2).val)

abbrev Works {D k : ℕ} (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory)
    (A : Scheme (Bits n) (Q).padded (Q).estimates Seeds D k) :=
  Verified J (checkedSlot G b c j ctx θ p τ q) ((X).estimate i q.1 q.2)
    p.site (fun z => decide (lookupIndex (P).index τ z = target))
    (localWitness G b c j p q) (RecorderControllerSetup.inner G pad) A

end
end OwfCommit.CandidateCheck
