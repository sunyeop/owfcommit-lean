import V19RecordProofRoutines
import V19FinishProofLast
import V19CHVNativeWitness

/-! The actual post-IH local verification uses the completed row's
wire, its lookup seed, and the same decoded witness at both endpoints. -/

namespace OwfCommit.V19FinishProof
open ClassicalInteraction Matrix V19FlowProofPlan V19ResponderProofLocal
open V19MotionProof
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19RecordProofSetup V19RecordProofNative V19PublicKey
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19HeavyValidOpenings
open private OwfCommit.V19HeavyValidOpenings.valueAt from V19HeavyValidOpenings
open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "N" => (Q).circuit
local notation "Bank" => V19HeavyBankSize.capacity I f n (Q).T
local notation "Sites" => V19ProtectedMiss.sitesAt I f n
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b
local notation "Fp" => (V19SourceExtraction.fingerprints (d n) b)
local notation "w" => V19Parameters.output n 0
local notation "rows" => V19SourceExtraction.pivots n (d n)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (q : V19CHVWireOracle.Coordinate (installed G b).circuit)

local notation "P" => V19OperationalPooledCHV.program X c j ctx
local notation "i" => (V19MarkedDecomposition.componentCopies S n c j)
local notation "J" => V19RecordProofNative.trial G b i q.1 q.2
local notation "L" => V19RecordProofNative.slot G b i q.1 q.2
local notation "D₀" => (OwfCommit.V19HeavyCapturedCut.recording I f N n h
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "B" => (V19CHVWireOracle.ready X c j ctx θ p τ ⟨q.1,q.2,(N).initial,(D₀).initial⟩)
local instance : Nonempty (Fin (Fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < Seeds; positivity⟩⟩

def checkedSlot : SourceStopExecution.Recorder.Operations Sites (Q).padded (localDim J)
    (Q).estimates Seeds (V19ProtectedMiss.indicesAt n) (2^b) (Bits (d n)) :=
  { (L) with
    accepted := fun z => (L).accepted z && checkSource (P).format θ (P).index τ
      ((L).index p.site z) ((P).format.labelSeed θ
        (lookupIndex (P).index τ ((L).index p.site z))) ((L).image p.site z)
    heavy := fun site z =>
      if site = p.site then (P).format.compatible θ (lookupIndex (P).index τ z) else (L).heavy site z
    fingerprint := (P).format.fingerprint θ }

def localWitness (z : Fin (localDim J)) : Bits n :=
  (OwfCommit.V19HeavyValidOpenings.valueAt I f n (basisOpened I f n J id z) p.site).2

theorem room_full (step : ℕ) (lt : step < (V19PublicTheorem.protocol I.wire f).rounds n) :
    used G b step + (Q).T ≤ Bank := by
  have t : used G b step + (Q).T ≤ (step+1)*(Q).T := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left step (Nat.sub_le _ _)) le_rfl
  exact t.trans ((Nat.mul_le_mul_right _ lt).trans (Nat.le_succ _))

variable (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n)))

def endpoint :=
  V19ResponderProofEmbed.route
    (V19CHVSharedTerminal.readyChecked P (θ,p) τ B target)
    (Option.map fun y => (V19CHVNativeWitness.basisWitness X i q.1 q.2 p.site y.2.2).val)

abbrev Works {D k : ℕ} (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory)
    (A : Scheme (Bits n) (Q).padded (Q).estimates Seeds D k) :=
  Verified J (checkedSlot G b c j ctx θ p τ q) ((X).estimate i q.1 q.2)
    p.site (fun z => decide (lookupIndex (P).index τ z = target))
    (localWitness G b c j p q) (V19RecordProofSetup.inner G pad) A

end
end OwfCommit.V19FinishProof
