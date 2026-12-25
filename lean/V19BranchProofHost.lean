import V19BranchProofEngine
import V19BranchProofTransfer
import V19BranchProofBanks
import V19RecordProofPadded

/-! Instantiate the campaign engine on the sender of the registered
two-bank measurement. Only the bare sender has to be implemented. -/
namespace OwfCommit.V19BranchProofHost

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width memory interpreter)
open V19TailProofCode (Point point payload)
open V19RecordProofConcrete (parameters)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19RecordProofPadded (embed)
open V19BranchProofBanks (related)
open V19BranchProofNative (fields body charge limit Enough)
open V19CampaignProofQuery (Engine ticks query)
open V19CampaignProofNode (History)
open V19CHVWireOracle (selectedOffset)
open V19CHVPrefixExecution (Pick Coord)
open V19ResponderProofLink (Live)
open V19FlowProofPlan (Plan Bounded)
open V19EmitProofRows (rows coin)
open V19PropagateProof (runQueries)
open V19BranchProofTransfer (codeLength)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a b : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G).setup b).input b).native
local notation "m₀" => V19SourceExtraction.pivots n (d n)
local notation "w₀" => V19Parameters.output n 0
local notation "len₀" => V19SourceExtraction.labelWidth n (d n)
local notation "rule₀" => (V19Abort.rule I.wire f).valid n
local notation "D₀" => memory A n


theorem suffix (stage k off m w pos : ℕ) (q : Point) (fit : A.gates.fuel n ≤ k)
    (cap : w+m ≤ k) :
    Live (related G b stage) (related G b stage) id
      (V19TailProof.honest A n k rule₀ off m w pos q) (m*3)
      (V19CHVWireOracle.honest (Q).circuit rule₀ off m w pos q) := by
  have Z := V19BranchProofBanks.zero G b stage
  exact V19TailProof.live A n k rule₀ off (C := (Q).circuit)
    (R := related G b stage) id Z (fun _ => V19BranchProofBanks.mix G b stage (PMF.uniformOfFintype _))
    (fun j t u => V19BranchProofBanks.send G b stage LinearMap.id j t u _
      (V19SendProofLaw.live P A n k fit j t u)) m w pos q cap

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    (cfg : V19CHVDiscreteCut.Parameters) (r k : ℕ) (cut : Fin (V19SourceExtraction.pivots n (d n)+1))

local notation "prob" => coin cfg h
local notation "off" => selectedOffset X c j
local notation "raw" => V19BranchProofNative.query hf C W P A n k
local notation "time" => V19BranchProofNative.ticks m₀ cut.val

def engine : Engine X cut D₀ k where
  coin := V19TailProofCoins.draw (width A n) k (Nat.clog 2 (cut.val+1))
  body p := body hf C W P A n k (off p) prob r
  step := 1
  last p := V19TailProof.honest A n k rule₀ (off p) (m₀-cut.val) w₀ cut.val
  finalTime := (m₀-cut.val)*3

local notation "E" => engine hf C W P A n h sign a b c j cfg r k cut

theorem clock : ticks E = time := rfl

theorem same (p : Pick X) (q : Point) (y : Bits len₀) :
    query E p q y = raw (off p) prob r m₀ w₀ cut q y := by
  have eq : V19CampaignProofTail.suffix X cut ((E).last p) =
      V19BranchProofAttach.suffix (w := w₀) cut
        (V19TailProof.honest A n k rule₀ (off p) (m₀-cut.val) w₀ cut.val) := by
    funext o
    rcases o with _|⟨t,u⟩ <;> rfl
  rw [query,eq]
  rfl

end
end OwfCommit.V19BranchProofHost
