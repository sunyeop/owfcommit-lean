import OwfCommit.Extraction.CandidateCheck.Ready
import OwfCommit.Extraction.CandidateCheck.Matched

/-! The concrete scheduled checker has the same final answer law as
the measured plan at any completed transcript and control. -/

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

attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "Q" => installed G b

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (q : CHVWireOracle.Coordinate (installed G b).circuit)

variable (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n)))
variable {D k : ℕ} (pad : Operator D →ₗ[ℂ] Operator G.circuit.memory)
    (A : Scheme (Bits n) (installed G b).padded (installed G b).estimates
      (2^TreeSourceExtraction.fingerprintBits (d n) b) D k)

attribute [local irreducible] ResponseSamplerLink.Final ResponseSamplerEmbed.route
  CHVSharedTerminal.checkedProgram RepairOperation.Restricts CandidateCheck.focus

theorem ready (step : ℕ) (lt : step < (PublicTheorem.protocol I.wire f).rounds n)
    (H : Works G b c j ctx θ p τ q target pad A) :
    ResponseSamplerLink.Final (rel G b pad step) (A.plan p) (A.time (Q).T)
      (endpoint G b c j ctx θ p τ q target) := by
  rw [CandidateCheckReady.endpoint_eq G b c j ctx θ p τ q target]
  exact matched G b c j ctx θ p τ q target pad A step lt H

end
end OwfCommit.CandidateCheck
