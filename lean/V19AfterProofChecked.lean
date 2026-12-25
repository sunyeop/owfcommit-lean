import V19AfterProofReport
import V19CampaignProofSupport
import V19ResponderProofSubset

/-! A checked terminal only runs on successful completion labels. Its
correctness therefore only needs to hold inside the public budget. -/
namespace OwfCommit.V19AfterProofChecked

open ClassicalInteraction
open V19PublicKey (Index)
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (constant bind)
open V19ResponderProofLink (Relation Final)
open V19CHVPrefixExecution (Schedule Pick Coord Tape target)
open V19CHVWireOracle (completeProgram)
open V19AfterProofReport (report_pull checked)
open V19CampaignProofSupport (Output)
open V19CampaignProofTag (report)
open V19FinishProof (endpoint)
open V19ResponderProofSubset (Tracks)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
    (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
    (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)

local notation "X" => ((G.setup b).input b).native
local notation "label₀" => target (b := b) c j ctx v

theorem final_of_tracks (pick : Pick X) (τ : Tape n (d n)) (q : Coord X)
    {D k s t : ℕ} {R : Relation (X).recorder.circuit.memory D}
    {U : Plan (Option (Coord X)) D k} (Q : Option (Coord X) → Plan (Option (Bits n)) D k)
    (jobs_ok : Tracks R R id (fun x => Output U s (some x)) U s
      (completeProgram X c j v.1 pick q))
    (abort : Q none = constant none)
    (last : ∀ x, Output U s (some x) →
      Final R (Q (some x)) t (endpoint G b c j ctx v.1 pick τ x label₀)) :
    Final R (bind U s Q) (s+t) (report X c j ctx v (some (pick,τ,q))) := by
  intro test ht
  rw [report_pull G b c j ctx v pick τ q]
  exact jobs_ok.read (V := checked G b c j ctx v pick τ) (Q' := Q)
    rfl abort last test ht

end
end OwfCommit.V19AfterProofChecked
