import V19BranchProofHost
import V19JobProofEndpoint

/-! The local row law is transported through the retained root and
source banks. The common query then has the ordinary native sender
as its only active private memory. -/
namespace OwfCommit.V19BranchProofChosen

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

open V19BranchProofHost (engine suffix)
open V19BranchProofEngine (Valid)
open V19BranchProofTransfer (Transfers covers)
open V19BranchProofNative (room)
open V19MarkedDecomposition (componentCopies)
open V19JobProofSource (selected)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    (cfg : V19CHVDiscreteCut.Parameters) (r k : ℕ) (cut : Fin (V19SourceExtraction.pivots n (d n)+1))

local notation "prob" => coin cfg h
local notation "off" => selectedOffset X c j
local notation "raw" => V19BranchProofNative.query hf C W P A n k
local notation "time" => V19BranchProofNative.ticks m₀ cut.val

variable (p : Pick ((((parameters I f n h sign a P A).setup b).input b).native)) (stage : ℕ) {z : ℕ}
local notation "r₀" => (m₀-cut.val)
local notation "u₀" => cut.val
local notation "E" => engine hf C W P A n h sign a b c j cfg r k cut
local notation "R" => related G b stage
local notation "O" => selected I f n (componentCopies S n c j) p.site
local notation "Limit" => limit A n m₀ w₀ z
local notation "Charge" => charge A n (w₀+m₀)

theorem site : off p = O :=
  V19JobProofEndpoint.selected_offset X c j p

theorem transfer (hr : 0 < r) :
    Transfers I f P A n (off p) prob r hr R (rows X c j cfg r hr p) := by
  intro pos width₀ q use y slot plan ok
  exact V19PivotProofBanksInstalled.transfer G b c j cfg r hr p pos width₀ q use y
    (D := memory A n) (k := slot) (t := 1) LinearMap.id stage plan ok

theorem valid (hr : 0 < r) (small : Enough hf C W P A n k O prob r m₀ w₀ z) :
    Valid c j p E R (rows X c j cfg r hr) codeLength Limit Charge := by
  have fit := V19BranchProofNative.Enough.bits hf C W P A small cut
  have left := V19BranchProofNative.Enough.tail hf C W P A small cut
  have fits : Enough hf C W P A n k (off p) prob r m₀ w₀ z := by
    rw [site P A n h sign a b c j p]
    exact small
  refine ⟨V19TailProofCoins.bounded (width A n) k _ fit,
    V19TailProofCoins.law (width A n) k _ fit,
    V19BranchProofBanks.zero G b stage,?_,?_,?_⟩
  · intro Z inst μ U V h₀
    exact V19BranchProofBanks.mix G b stage μ U V h₀
  · exact covers hf C W P A cut hr fits (transfer P A n h sign a b c j cfg r p stage hr)
  · intro q
    exact ⟨V19TailProof.bounded A n k rule₀ (off p) r₀ w₀ u₀ q small.fuel left,
      suffix P A n h sign a b stage k (off p) r₀ w₀ u₀ q small.fuel left⟩

theorem bound (hr : 0 < r) (small : Enough hf C W P A n k O prob r m₀ w₀ z)
    (q : Point) (hq : (point q).length ≤ z) (y : Bits len₀) :
    Bounded (raw O prob r m₀ w₀ cut q y) time := by
  have H := valid hf C W P A n h sign a b c j cfg r k cut p 0 hr small
  have D := H.bound q y (room A n m₀ w₀ z cut q hq)
  rw [V19BranchProofHost.same hf C W P A n h sign a b c j cfg r k cut p q y,
    site P A n h sign a b c j p] at D
  exact D

open V19CHVPrefixExecution (Schedule target)

theorem live (hr : 0 < r) (small : Enough hf C W P A n k O prob r m₀ w₀ z)
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)
    (q : Point) (hq : (point q).length ≤ z) :
    Live R R id (raw O prob r m₀ w₀ cut q (target (b := b) c j ctx v)) time
      (runQueries X c j ctx (rows X c j cfg r hr) cut v p q) := by
  have H := valid hf C W P A n h sign a b c j cfg r k cut p stage hr small
  have D := H.live ctx v q (room A n m₀ w₀ z cut q hq)
  rw [V19BranchProofHost.same hf C W P A n h sign a b c j cfg r k cut p q (target (b := b) c j ctx v),
    site P A n h sign a b c j p] at D
  exact D

end
end OwfCommit.V19BranchProofChosen
