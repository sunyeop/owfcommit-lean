import V19BranchProofChosen
import V19BranchProofReport

/-! The same query on a single padded sender workspace. Both the
measured-selector law and the retained-bank relation are preserved,
even when a sender aborts partway through the request. -/
namespace OwfCommit.V19BranchProofPadded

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


open V19MarkedDecomposition (componentCopies)
open V19JobProofSource (selected)
open V19FlowProofExtend (extend)
open V19CHVPrefixExecution (Schedule target)
open V19PropagateProof (precision precision_pos)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    (cfg : V19CHVDiscreteCut.Parameters) (t k : ℕ) (cut : Fin (V19SourceExtraction.pivots n (d n)+1))

local notation "prob" => coin cfg h
local notation "off" => selectedOffset X c j
local notation "raw" => V19BranchProofNative.query hf C W P A n k
local notation "time" => V19BranchProofNative.ticks m₀ cut.val

variable (p : Pick ((((parameters I f n h sign a P A).setup b).input b).native)) (stage left right : ℕ) {z : ℕ}

local notation "O" => selected I f n (componentCopies S n c j) p.site
local notation "r" => precision m₀ n t
local notation "e" => embed I f n h sign a P A left right
local notation "R" => rel G b (slice e) stage
local notation "small₀" => Enough hf C W P A n k O prob r m₀ w₀ z

theorem bounded (small : small₀) (q : Point) (hq : (point q).length ≤ z)
    (y : Bits len₀) :
    Bounded (extend left right (raw O prob r m₀ w₀ cut q y)) time :=
  V19FlowProofExtend.bounded left right _
    (V19BranchProofChosen.bound hf C W P A n h sign a b c j cfg r k cut p
      (precision_pos _ _ _) small q hq y)

theorem length (q : Point) (hq : (point q).length ≤ z) (y : Bits len₀)
    (history : List (Bits k)) (out : History Point m₀ w₀)
    (eq : (extend left right (raw O prob r m₀ w₀ cut q y)).output history = some out) :
    (point out.2).length ≤ V19BranchProofReport.total A n m₀ w₀ z :=
  (V19BranchProofReport.length hf C W P A n k O prob r m₀ w₀ cut q y history out eq).trans
    (Nat.add_le_add_right hq _)

theorem live (small : small₀)
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)
    (q : Point) (hq : (point q).length ≤ z) :
    Live R R id (extend left right (raw O prob r m₀ w₀ cut q (target (b := b) c j ctx v)))
      time (runQueries X c j ctx (rows X c j cfg r (precision_pos _ _ _)) cut v p q) :=
  V19BranchProofBanks.widen G b stage e
    (V19FlowProofExtend.eval_extend left right
      (raw O prob r m₀ w₀ cut q (target (b := b) c j ctx v)) time)
    (V19BranchProofChosen.live hf C W P A n h sign a b c j cfg r k cut p stage
      (precision_pos _ _ _) small ctx v q hq)

end
end OwfCommit.V19BranchProofPadded
