import OwfCommit.Extraction.QuerySuffix.Run
import OwfCommit.Extraction.BranchCircuits.Banks
import OwfCommit.Recording.Controller.Concrete
import OwfCommit.Recording.Construction.Tag

/-! The post-query controller acts on the ordinary sender while both
retained banks stay in the same relation at the start of the copy. -/
namespace OwfCommit.QuerySuffixNative

open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (Program width memory)
open HonestSuffixCode (Point point)
open MeasuredProgramPlan (Plan)
open RecorderControllerConcrete (parameters)
open RecorderControllerNative (slice)
open RecorderControllerSetup (rel)
open BranchCircuitBanks (related)
open CHVPrefixExecution (Schedule Pick Coord Tape target)
open CHVWireOracle (completeProgram)
open TrialWireValid (start)
open QuerySuffixSize (ticks limit post_le)
open QuerySuffixPad (pad_live)
open QuerySuffixRun (dim jobs run stop)
open ResponseSamplerLink (Live Final)
open MarkedDecomposition (componentCopies)
open SelectedSourceIH (copyStart)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : Program) (b k left right : ℕ)
    (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "G" => parameters I f n h sign a P A
local notation "X" => (((G).setup b).input b).native
local notation "i" => componentCopies S n c j
local notation "stage" => copyStart I.wire f n i
local notation "entry" => start (p := width A n) rfl left right
local notation "R₀" => rel G b (slice entry) stage
local notation "bound" => ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n) ≤ k

theorem live (θ : Fin contexts) (pick : Pick X) (q : Point)
    (fuel : A.gates.fuel n ≤ k) (cap : bound) :
    Live R₀ R₀ id (jobs A I f n k left right i pick.site q) (ticks I f n)
      (completeProgram X c j θ pick q) := by
  have ok : Live (related G b stage) (related G b stage) id
      (SourceJobEndpoint.post A I f n k i pick.site q)
      (SourceJobEndpoint.postTicks I f n pick.site) (completeProgram X c j θ pick q) :=
    SourceJobEndpoint.complete_live X c j θ pick A k (R := related G b stage) id
      (BranchCircuitBanks.zero G b stage)
      (fun j t u => BranchCircuitBanks.send G b stage LinearMap.id j t u _
        (SenderCircuitLaw.live P A n k fuel j t u))
      (BranchCircuitBanks.mix G b stage) q cap
  exact pad_live (p := width A n) left right (post_le I f n pick.site) ok

end
end OwfCommit.QuerySuffixNative
