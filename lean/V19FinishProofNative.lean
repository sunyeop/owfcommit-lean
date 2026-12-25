import V19FinishProofReady
import V19FinishProofMatched

/-! The concrete scheduled checker has the same final answer law as
the measured plan at any completed transcript and control. -/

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

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "Q" => installed G b

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (q : V19CHVWireOracle.Coordinate (installed G b).circuit)

variable (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n)))
variable {D k : ℕ} (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory)
    (A : Scheme (Bits n) (installed G b).padded (installed G b).estimates
      (2^V19SourceExtraction.fingerprintBits (d n) b) D k)

attribute [local irreducible] V19ResponderProofLink.Final V19ResponderProofEmbed.route
  V19CHVSharedTerminal.checkedProgram V19MotionProof.Restricts V19FinishProof.focus

theorem ready (step : ℕ) (lt : step < (V19PublicTheorem.protocol I.wire f).rounds n)
    (H : Works G b c j ctx θ p τ q target pad A) :
    V19ResponderProofLink.Final (rel G b pad step) (A.plan p) (A.time (Q).T)
      (endpoint G b c j ctx θ p τ q target) := by
  rw [V19FinishProofReady.endpoint_eq G b c j ctx θ p τ q target]
  exact matched G b c j ctx θ p τ q target pad A step lt H

end
end OwfCommit.V19FinishProof
