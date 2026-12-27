import OwfCommit.Extraction.CandidateCheck.Wire
import OwfCommit.Extraction.CandidateCheck.Terminal

/-! Identify the checked native operation on the full recorder with
the cyclic lift of the checked one-slot operation. -/

namespace OwfCommit.CandidateCheckReadyOps
open CandidateCheck
open HeavySlotRotation HeavyHistoryWorkspace RetainedWorkspace
open private OwfCommit.CHVJointOracle.readyOperations from OwfCommit.Extraction.CHV.JointOracle
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open RecorderControllerSetup RecorderControllerNative PublicHashKey
open OperationalPooledCHV NativeIHSource InteractiveHashing
open HeavyValidOpenings
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut

attribute [local irreducible] ProtocolGrid.schedule

open SourceStopExecution.Recorder (Operations)

theorem lift {Θ X : Type} [Fintype X] {r m W u l k sites padded estimates seeds indices fingerprints : ℕ}
    [NeZero W] (J : Instrument X m) (L : Operations sites padded (localDim J)
      estimates seeds indices fingerprints (Bits u)) (E : Instrument (Option (Fin estimates)) m)
    (F : NativeIHSource.Format Θ u (k+l) seeds fingerprints) (θ : Θ)
    (index : Fin indices ≃ Bits k) (site : Fin sites) (τ : PublicTranscript l k)
    (B : NativeIHSource.Ready (sites := sites) (padded := padded) (d := dim J W r)
      (estimates := estimates) (indices := indices) F θ)
    (base : B.base = cyclic J W r L E)
    (seed : ∀ z, B.sourceSeed z = F.labelSeed θ (lookupIndex index τ (B.base.index site z))) :
    B.operationsAt site index τ = cyclic J W r
      { L with
        accepted := fun z => L.accepted z && checkSource F θ index τ
          (L.index site z) (F.labelSeed θ (lookupIndex index τ (L.index site z))) (L.image site z)
        heavy := fun s z =>
          if s = site then F.compatible θ (lookupIndex index τ z) else L.heavy s z
        fingerprint := F.fingerprint θ } E := by
  rw [NativeIHSource.Ready.operationsAt,funext seed,base]
  rfl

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

theorem ops : (Q).ops i q.1 q.2 = cyclic J Bank G.sourceRef L E := by
  rfl

theorem start : (B).base = (Q).ops i q.1 q.2 := by
  rfl

theorem base : (B).base = cyclic J Bank G.sourceRef L E := by
  exact (start G b c j ctx θ p τ q).trans (ops G b c j q)

theorem seed (z : Fin (N).memory) :
    (B).sourceSeed z = (P).format.labelSeed θ (lookupIndex (P).index τ ((B).base.index p.site z)) := by
  rfl

attribute [local irreducible] HeavyHistoryWorkspace.cyclic NativeIHSource.Ready.operationsAt

theorem operations : R₀ = R₁ := by
  exact lift (W := Bank) (r := G.sourceRef) J L E (P).format θ (P).index p.site τ B
    (base G b c j ctx θ p τ q) (seed G b c j ctx θ p τ q)

theorem witness (z : Fin ((Q).circuit.memory)) :
    (CHVNativeWitness.basisWitness X i q.1 q.2 p.site z).val =
      localWitness G b c j p q (focus J Bank G.sourceRef z) := by
  rfl

theorem alive : (B).start.alive = true := by
  rfl

end
end OwfCommit.CandidateCheckReadyOps
