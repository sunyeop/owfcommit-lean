import OwfCommit.Recording.Construction.Tag
import OwfCommit.Extraction.CandidateCheck.Wire

/-! The reported value decodes the same checked basis read as the
terminal endpoint. Keep the completion program and its abort branch
explicit so the composition is an equality of pulled-back effects. -/
namespace OwfCommit.QuerySuffixReport

open ClassicalInteraction
open PublicHashKey (Index)
open HeavyParentInstrument (Program)
open CHVPrefixExecution (Schedule Pick Coord Tape target)
open CHVWireOracle (completeProgram)
open RecorderConstructionTag (report)
open CandidateCheck (endpoint)
open ResponseSamplerEmbed (pull_route pull_constant)
open EffectBound (pull pull_continueWith)
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.CHVOutputOracle.orAbort from OwfCommit.Extraction.CHV.OutputOracle
open private OwfCommit.CHVReturnedOracle.attach from OwfCommit.Extraction.CHV.ReturnedOracle
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

private theorem pull_report {X Y : Type} {m : ℕ} (P : Program X m) (f : X → Y)
    (A : Y → Operator m) :
    pull (OwfCommit.CHVSourceInput.reportMap P f) A = pull P (A ∘ f) := rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
    (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
    (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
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
  rw [report,pull_route,CHVDecodedOracle.program,pull_report,
    CHVReturnedOracle.returnedProgram,CHVOutputOracle.completeWith,
    pull_continueWith,pull_continueWith]
  apply congrArg (pull _)
  funext z
  cases z with
  | none =>
    rw [OwfCommit.CHVOutputOracle.orAbort,checked,Option.elim,Option.elim,pull_constant,pull_constant]
    rfl
  | some x =>
    rw [OwfCommit.CHVOutputOracle.orAbort,checked,Option.elim,Option.elim,
      OwfCommit.CHVReturnedOracle.attach,pull_report,endpoint,pull_route]
    apply congrArg (pull _)
    funext out
    cases out <;> rfl

end
end OwfCommit.QuerySuffixReport
