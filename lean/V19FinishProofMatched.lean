import V19FinishProofWire
import V19FinishProofTerminal
import V19FinishProofServes

/-! Connect the checked controller to the concrete scheduled source
at an arbitrary completed transcript and control. -/


namespace OwfCommit.V19FinishProof
open ClassicalInteraction Matrix V19FlowProofPlan V19ResponderProofLocal
open V19MotionProof V19HeavyHistoryWorkspace V19RetainedWorkspace
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19RecordProofSetup V19RecordProofNative V19PublicKey
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19HeavyValidOpenings

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Bank" => V19HeavyBankSize.capacity I f n (Q).T
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (q : V19CHVWireOracle.Coordinate (installed G b).circuit)

local notation "i" => (V19MarkedDecomposition.componentCopies S n c j)
local notation "J" => V19RecordProofNative.trial G b i q.1 q.2


variable (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n)))
variable {D k : ℕ} (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory)
    (A : Scheme (Bits n) (installed G b).padded (installed G b).estimates
      (2^V19SourceExtraction.fingerprintBits (d n) b) D k)

attribute [local irreducible] V19ResponderProofLink.Final V19ResponderProofEmbed.route
  V19CHVSharedTerminal.checkedProgram V19FinishProof.focus

local instance : Nonempty (Fin (2^V19SourceExtraction.fingerprintBits (d n) b)) :=
  ⟨⟨0,by positivity⟩⟩

local instance : NeZero (V19HeavyBankSize.capacity I f n (installed G b).T) :=
  ⟨Nat.succ_ne_zero _⟩

local notation "P" => V19OperationalPooledCHV.program X c j ctx

theorem rel_eq (step : ℕ) :
    rel G b pad step = (fun M B => Restricts J Bank G.sourceRef (used G b step) M
      (V19RecordProofSetup.inner G pad B)) := by
  rfl

theorem matched (step : ℕ) (lt : step < (V19PublicTheorem.protocol I.wire f).rounds n)
    (H : Works G b c j ctx θ p τ q target pad A) :
    V19ResponderProofLink.Final (rel G b pad step) (A.plan p) (A.time (Q).T)
      (V19ResponderProofEmbed.route
        (V19CHVSharedTerminal.checkedProgram
          (cyclic J Bank G.sourceRef (checkedSlot G b c j ctx θ p τ q) ((X).estimate i q.1 q.2))
          p.site (fun z => decide (lookupIndex (P).index τ z = target)) true
          p.schedule p.slots.1 p.slots.2)
        (Option.map fun y => localWitness G b c j p q (focus J Bank G.sourceRef y.2.2))) := by
  rw [rel_eq G b c j q pad step]
  exact Verified.checked («J» := J) (W := Bank) (r := G.sourceRef)
    (used := used G b step) H p (room_full G b step lt)

end
end OwfCommit.V19FinishProof
