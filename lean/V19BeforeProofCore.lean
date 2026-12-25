import V19JobProofEndpoint
import V19BranchProofBanks
import V19RecordProofPadded
import V19CampaignProofChoice

/-! The jobs preceding the chosen source use only the sender. Each
ordinary send acts trivially on both retained banks at the copy start. -/
namespace OwfCommit.V19BeforeProof

open ClassicalInteraction V19PublicKey
open V19UniformSender (Program memory)
open V19JobProofEndpoint (preTicks)
open V19TailProofCode (Point)
open V19RecordProofSetup (installed)
open V19RecordProofConcrete (parameters)
open V19BranchProofBanks (related)
open V19ResponderProofLink (Live)
open V19SelectedSourceIH (copyStart jobs)
open V19ProtectedMiss (sitesAt)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19CHVPrefixExecution (Pick)
open V19MarkedDecomposition (componentCopies)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (A : Program) (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true)
  (sign : Bool) (a : ℕ) (P : BitProtocol) (b k : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f
local notation "C₀" => (installed G b).circuit
local notation "X" => (((G).setup b).input b).native

variable (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
  (site : Fin (sitesAt I f n)) (q : Point)
  (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k)

local notation "stage" => copyStart I.wire f n i
local notation "R₀" => related G b stage
local notation "work" => (jobs I.wire f n h i).take site.val
local notation "plan" => V19JobProofEndpoint.pre A I f n k i site q
local notation "native" => V19HeavyParentInstrument.jobs (C := C₀) (V19Abort.rule I.wire f)
  n work stage (some q)

include bound cap in
theorem raw_live : Live R₀ R₀ id plan (preTicks I f n site) native := by
  have send : ∀ j t (u : Message), Live R₀ R₀ id (V19SendProofPlan.send A n k j t u) 1
      (V19HeavyParentInstrument.Program.send ((C₀).send j t u)) :=
    fun j t u => V19BranchProofBanks.send G b stage LinearMap.id j t u _
      (V19SendProofLaw.live P A n k bound j t u)
  exact V19JobProofEndpoint.pre_live (normal := h) A k (B := C₀) (R := R₀)
    id (V19BranchProofBanks.zero G b stage) send (V19BranchProofBanks.mix G b stage) i site q cap

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (p : Pick (((parameters I f n h sign a P A).setup b).input b).native)

local notation "copy" => componentCopies S n c j
local notation "rel₀" => related G b (copyStart I.wire f n copy)

include bound cap in
theorem raw_choice :
    Live rel₀ rel₀ id (V19JobProofEndpoint.pre A I f n k copy p.site q)
      (preTicks I f n p.site) (V19CampaignProofChoice.jobsAt X c j p (some q)) :=
  raw_live A I f n h sign a P b k copy p.site q bound cap

end
end OwfCommit.V19BeforeProof
