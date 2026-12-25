import V19AfterProofRun
import V19BranchProofBanks
import V19RecordProofConcrete
import V19CampaignProofTag

/-! The post-query controller acts on the ordinary sender while both
retained banks stay in the same relation at the start of the copy. -/
namespace OwfCommit.V19AfterProofNative

open ClassicalInteraction
open V19PublicKey (Index)
open V19UniformSender (Program width memory)
open V19TailProofCode (Point point)
open V19FlowProofPlan (Plan)
open V19RecordProofConcrete (parameters)
open V19RecordProofNative (slice)
open V19RecordProofSetup (rel)
open V19BranchProofBanks (related)
open V19CHVPrefixExecution (Schedule Pick Coord Tape target)
open V19CHVWireOracle (completeProgram)
open V19SlotProofValid (start)
open V19AfterProofSize (ticks limit post_le)
open V19AfterProofPad (pad_live)
open V19AfterProofRun (dim jobs run stop)
open V19ResponderProofLink (Live Final)
open V19MarkedDecomposition (componentCopies)
open V19SelectedSourceIH (copyStart)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : Program) (b k left right : ℕ)
    (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ}

local notation "S" => V19Grid.schedule I.wire f
local notation "G" => parameters I f n h sign a P A
local notation "X" => (((G).setup b).input b).native
local notation "i" => componentCopies S n c j
local notation "stage" => copyStart I.wire f n i
local notation "entry" => start (p := width A n) rfl left right
local notation "R₀" => rel G b (slice entry) stage
local notation "bound" => V19Parameters.output n 0 + V19SourceExtraction.pivots n (d n) ≤ k

theorem live (θ : Fin contexts) (pick : Pick X) (q : Point)
    (fuel : A.gates.fuel n ≤ k) (cap : bound) :
    Live R₀ R₀ id (jobs A I f n k left right i pick.site q) (ticks I f n)
      (completeProgram X c j θ pick q) := by
  have ok : Live (related G b stage) (related G b stage) id
      (V19JobProofEndpoint.post A I f n k i pick.site q)
      (V19JobProofEndpoint.postTicks I f n pick.site) (completeProgram X c j θ pick q) :=
    V19JobProofEndpoint.complete_live X c j θ pick A k (R := related G b stage) id
      (V19BranchProofBanks.zero G b stage)
      (fun j t u => V19BranchProofBanks.send G b stage LinearMap.id j t u _
        (V19SendProofLaw.live P A n k fuel j t u))
      (V19BranchProofBanks.mix G b stage) q cap
  exact pad_live (p := width A n) left right (post_le I f n pick.site) ok

end
end OwfCommit.V19AfterProofNative
