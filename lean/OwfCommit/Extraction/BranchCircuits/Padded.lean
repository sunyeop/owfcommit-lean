import OwfCommit.Extraction.BranchCircuits.Chosen
import OwfCommit.Extraction.BranchCircuits.Report

/-! The same query on a single padded sender workspace. Both the
measured-selector law and the retained-bank relation are preserved,
even when a sender aborts partway through the request. -/
namespace OwfCommit.BranchCircuitPadded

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


open MarkedDecomposition (componentCopies)
open SourceJobSource (selected)
open MeasuredProgramExtend (extend)
open CHVPrefixExecution (Schedule target)
open EffectBound (precision precision_pos)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
    (cfg : CHVDiscreteCut.Parameters) (t k : ℕ) (cut : Fin (TreeSourceExtraction.pivots n (d n)+1))

local notation "prob" => coin cfg h
local notation "off" => selectedOffset X c j
local notation "raw" => BranchCircuitNative.query hf C W P A n k
local notation "time" => BranchCircuitNative.ticks m₀ cut.val

variable (p : Pick ((((parameters I f n h sign a P A).setup b).input b).native)) (stage left right : ℕ) {z : ℕ}

local notation "O" => selected I f n (componentCopies S n c j) p.site
local notation "r" => precision m₀ n t
local notation "e" => embed I f n h sign a P A left right
local notation "R" => rel G b (slice e) stage
local notation "small₀" => Enough hf C W P A n k O prob r m₀ w₀ z

theorem bounded (small : small₀) (q : Point) (hq : (point q).length ≤ z)
    (y : Bits len₀) :
    Bounded (extend left right (raw O prob r m₀ w₀ cut q y)) time :=
  MeasuredProgramExtend.bounded left right _
    (BranchCircuitChosen.bound hf C W P A n h sign a b c j cfg r k cut p
      (precision_pos _ _ _) small q hq y)

theorem length (q : Point) (hq : (point q).length ≤ z) (y : Bits len₀)
    (history : List (Bits k)) (out : History Point m₀ w₀)
    (eq : (extend left right (raw O prob r m₀ w₀ cut q y)).output history = some out) :
    (point out.2).length ≤ BranchCircuitReport.total A n m₀ w₀ z :=
  (BranchCircuitReport.length hf C W P A n k O prob r m₀ w₀ cut q y history out eq).trans
    (Nat.add_le_add_right hq _)

theorem live (small : small₀)
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)
    (q : Point) (hq : (point q).length ≤ z) :
    Live R R id (extend left right (raw O prob r m₀ w₀ cut q (target (b := b) c j ctx v)))
      time (runQueries X c j ctx (rows X c j cfg r (precision_pos _ _ _)) cut v p q) :=
  BranchCircuitBanks.widen G b stage e
    (MeasuredProgramExtend.eval_extend left right
      (raw O prob r m₀ w₀ cut q (target (b := b) c j ctx v)) time)
    (BranchCircuitChosen.live hf C W P A n h sign a b c j cfg r k cut p stage
      (precision_pos _ _ _) small ctx v q hq)

end
end OwfCommit.BranchCircuitPadded
