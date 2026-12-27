import OwfCommit.Extraction.BranchCircuits.Host
import OwfCommit.Extraction.JobIntervals.Endpoint

/-! The local row law is transported through the retained root and
source banks. The common query then has the ordinary native sender
as its only active private memory. -/
namespace OwfCommit.BranchCircuitChosen

open ClassicalInteraction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width memory interpreter)
open HonestSuffixCode (Point point payload)
open RecorderControllerConcrete (parameters)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open RecorderControllerPadded (embed)
open BranchCircuitBanks (related)
open BranchCircuitNative (fields body charge limit Enough)
open RecorderConstructionQuery (Engine ticks query)
open RecorderConstructionNode (History)
open CHVWireOracle (selectedOffset)
open CHVPrefixExecution (Pick Coord)
open ResponseSamplerLink (Live)
open MeasuredProgramPlan (Plan Bounded)
open RowSynthesisRows (rows coin)
open EffectBound (runQueries)
open BranchCircuitTransfer (codeLength)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a b : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G).setup b).input b).native
local notation "m₀" => TreeSourceExtraction.pivots n (d n)
local notation "w₀" => ThresholdParameters.output n 0
local notation "len₀" => TreeSourceExtraction.labelWidth n (d n)
local notation "rule₀" => (ExchangeGrammar.rule I.wire f).valid n
local notation "D₀" => memory A n

open BranchCircuitHost (engine suffix)
open BranchCircuitEngine (Valid)
open BranchCircuitTransfer (Transfers covers)
open BranchCircuitNative (room)
open MarkedDecomposition (componentCopies)
open SourceJobSource (selected)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
    (cfg : CHVDiscreteCut.Parameters) (r k : ℕ) (cut : Fin (TreeSourceExtraction.pivots n (d n)+1))

local notation "prob" => coin cfg h
local notation "off" => selectedOffset X c j
local notation "raw" => BranchCircuitNative.query hf C W P A n k
local notation "time" => BranchCircuitNative.ticks m₀ cut.val

variable (p : Pick ((((parameters I f n h sign a P A).setup b).input b).native)) (stage : ℕ) {z : ℕ}
local notation "r₀" => (m₀-cut.val)
local notation "u₀" => cut.val
local notation "E" => engine hf C W P A n h sign a b c j cfg r k cut
local notation "R" => related G b stage
local notation "O" => selected I f n (componentCopies S n c j) p.site
local notation "Limit" => limit A n m₀ w₀ z
local notation "Charge" => charge A n (w₀+m₀)

theorem site : off p = O :=
  SourceJobEndpoint.selected_offset X c j p

theorem transfer (hr : 0 < r) :
    Transfers I f P A n (off p) prob r hr R (rows X c j cfg r hr p) := by
  intro pos width₀ q use y slot plan ok
  exact PivotCircuitBanksInstalled.transfer G b c j cfg r hr p pos width₀ q use y
    (D := memory A n) (k := slot) (t := 1) LinearMap.id stage plan ok

theorem valid (hr : 0 < r) (small : Enough hf C W P A n k O prob r m₀ w₀ z) :
    Valid c j p E R (rows X c j cfg r hr) codeLength Limit Charge := by
  have fit := BranchCircuitNative.Enough.bits hf C W P A small cut
  have left := BranchCircuitNative.Enough.tail hf C W P A small cut
  have fits : Enough hf C W P A n k (off p) prob r m₀ w₀ z := by
    rw [site P A n h sign a b c j p]
    exact small
  refine ⟨HonestSuffixCoins.bounded (width A n) k _ fit,
    HonestSuffixCoins.law (width A n) k _ fit,
    BranchCircuitBanks.zero G b stage,?_,?_,?_⟩
  · intro Z inst μ U V h₀
    exact BranchCircuitBanks.mix G b stage μ U V h₀
  · exact covers hf C W P A cut hr fits (transfer P A n h sign a b c j cfg r p stage hr)
  · intro q
    exact ⟨HonestSuffix.bounded A n k rule₀ (off p) r₀ w₀ u₀ q small.fuel left,
      suffix P A n h sign a b stage k (off p) r₀ w₀ u₀ q small.fuel left⟩

theorem bound (hr : 0 < r) (small : Enough hf C W P A n k O prob r m₀ w₀ z)
    (q : Point) (hq : (point q).length ≤ z) (y : Bits len₀) :
    Bounded (raw O prob r m₀ w₀ cut q y) time := by
  have H := valid hf C W P A n h sign a b c j cfg r k cut p 0 hr small
  have D := H.bound q y (room A n m₀ w₀ z cut q hq)
  rw [BranchCircuitHost.same hf C W P A n h sign a b c j cfg r k cut p q y,
    site P A n h sign a b c j p] at D
  exact D

open CHVPrefixExecution (Schedule target)

theorem live (hr : 0 < r) (small : Enough hf C W P A n k O prob r m₀ w₀ z)
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)
    (q : Point) (hq : (point q).length ≤ z) :
    Live R R id (raw O prob r m₀ w₀ cut q (target (b := b) c j ctx v)) time
      (runQueries X c j ctx (rows X c j cfg r hr) cut v p q) := by
  have H := valid hf C W P A n h sign a b c j cfg r k cut p stage hr small
  have D := H.live ctx v q (room A n m₀ w₀ z cut q hq)
  rw [BranchCircuitHost.same hf C W P A n h sign a b c j cfg r k cut p q (target (b := b) c j ctx v),
    site P A n h sign a b c j p] at D
  exact D

end
end OwfCommit.BranchCircuitChosen
