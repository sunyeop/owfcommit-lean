import V19CampaignProofTag
import V19FinishProofWire

/-! The reported value decodes the same checked basis read as the
terminal endpoint. Keep the completion program and its abort branch
explicit so the composition is an equality of pulled-back effects. -/
namespace OwfCommit.V19AfterProofReport

open ClassicalInteraction
open V19PublicKey (Index)
open V19HeavyParentInstrument (Program)
open V19CHVPrefixExecution (Schedule Pick Coord Tape target)
open V19CHVWireOracle (completeProgram)
open V19CampaignProofTag (report)
open V19FinishProof (endpoint)
open V19ResponderProofEmbed (pull_route pull_constant)
open V19PropagateProof (pull pull_continueWith)
open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput
open private OwfCommit.V19CHVOutputOracle.orAbort from V19CHVOutputOracle
open private OwfCommit.V19CHVReturnedOracle.attach from V19CHVReturnedOracle
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

private theorem pull_report {X Y : Type} {m : ℕ} (P : Program X m) (f : X → Y)
    (A : Y → Operator m) :
    pull (OwfCommit.V19CHVSourceInput.reportMap P f) A = pull P (A ∘ f) := rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
    (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
    (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)

local notation "X" => ((G.setup b).input b).native
local notation "C" => (X).recorder.circuit

def checked (p : Pick X) (τ : Tape n (d n)) (z : Option (Coord X)) :
    Program (Option (Bits n)) (C).memory :=
  z.elim (Program.pure none _) fun x => endpoint G b c j ctx v.1 p τ x (target (b := b) c j ctx v)

theorem report_pull (p : Pick X) (τ : Tape n (d n)) (q : Coord X)
    (A : Option (Bits n) → Operator (C).memory) :
    pull (report X c j ctx v (some (p,τ,q))) A =
      pull ((completeProgram X c j v.1 p q).continueWith (checked G b c j ctx v p τ)) A := by
  rw [report,pull_route,V19CHVDecodedOracle.program,pull_report,
    V19CHVReturnedOracle.returnedProgram,V19CHVOutputOracle.completeWith,
    pull_continueWith,pull_continueWith]
  apply congrArg (pull _)
  funext z
  cases z with
  | none =>
    rw [OwfCommit.V19CHVOutputOracle.orAbort,checked,Option.elim,Option.elim,pull_constant,pull_constant]
    rfl
  | some x =>
    rw [OwfCommit.V19CHVOutputOracle.orAbort,checked,Option.elim,Option.elim,
      OwfCommit.V19CHVReturnedOracle.attach,pull_report,endpoint,pull_route]
    apply congrArg (pull _)
    funext out
    cases out <;> rfl

end
end OwfCommit.V19AfterProofReport
