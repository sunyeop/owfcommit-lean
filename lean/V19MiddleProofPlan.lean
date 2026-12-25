import V19BranchProofPadded
import V19CampaignProofBound

/-! The query stage retains the selected source on its output. The
sender is kept in the same padded workspace throughout setup and all
rows. Exactness is required for the reached setup outputs only. -/
namespace OwfCommit.V19MiddleProofPlan

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width)
open V19TailProofCode (Point point payload)
open V19RecordProofConcrete (parameters)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19RecordProofPadded (embed)
open V19BranchProofNative (query ticks Enough)
open V19CampaignProofPrefix (Start Completed RowPlan beginRun readPrefix prefixPlan)
open V19CampaignProofSupport (Output)
open V19CHVPrefixExecution (Tape Pick Coord Schedule target)
open V19FlowProofPlan (Plan Bounded)
open V19EmitProofRows (rows coin)
open V19PropagateProof (runQueries precision precision_pos)
open V19SourceExtraction (pivots labelWidth)
open V19MarkedDecomposition (componentCopies)
open V19JobProofSource (selected)
open V19ProtectedMiss (sitesAt)
open V19FlowProofExtend (extend)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open V19ResponderProofSubset (Tracks)
open V19ResponderProofLink (Live Relation)
open V19CampaignProofBound (prefix_size prefix_live outputs)

abbrev current (I : Index F) (f : FunctionFamily d) (P : BitProtocol) (A : Program)
    (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a b : ℕ) :=
  ((((parameters I f n h sign a P A).setup b).input b).native)

abbrev dim (A : Program) (n left right : ℕ) := V19SlotProofValid.size (width A n) left right

abbrev Setup (I : Index F) (f : FunctionFamily d) (P : BitProtocol) (A : Program)
    (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool)
    (a b k left right : ℕ) :=
  Plan (Option (Start (current I f P A n h sign a b))) (dim A n left right) k

variable (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a b : ℕ)
    (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    (cfg : V19CHVDiscreteCut.Parameters) (t k : ℕ) (cut : Fin (pivots n (d n)+1))
    (left right : ℕ) (U : Setup I f P A n h sign a b k left right) (s : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => V19Grid.schedule I.wire f
local notation "X" => current I f P A n h sign a b
local notation "m₀" => pivots n (d n)
local notation "w₀" => V19Parameters.output n 0
local notation "len₀" => labelWidth n (d n)
local notation "D₀" => dim A n left right
local notation "slot" => componentCopies S n c j
local notation "coin₀" => coin cfg h
local notation "r₀" => precision m₀ n t
local notation "time" => ticks m₀ cut.val

def branch (y : Bits len₀) : RowPlan X D₀ k :=
  fun p q => extend left right (query hf C W P A n k (selected I f n slot p.site) coin₀ r₀
    m₀ w₀ cut q y)

local notation "branches" => branch hf C W P A n h sign a b c j cfg t k cut left right

def run (y : Bits len₀) :=
  prefixPlan X U s (branches y)

local notation "plan" => run hf C W P A n h sign a b c j cfg t k cut left right U s

variable {z : ℕ}

local notation "capacity" => (∀ i : Fin (sitesAt I f n),
  Enough hf C W P A n k (selected I f n slot i) coin₀ r₀ m₀ w₀ z)
local notation "limited" => (∀ p q, Output U s (some (p,q)) → (point q).length ≤ z)

theorem bounded (y : Bits len₀) (small : capacity) (limit : limited)
    (first : Bounded U s) :
    Bounded (plan y) (s+time) := by
  refine prefix_size X (P := branches y) (t := time) first ?_
  intro p q out
  exact V19BranchProofPadded.bounded hf C W P A n h sign a b c j cfg t k cut p
    left right (small p.site) q (limit p q out) y

theorem output_length (y : Bits len₀) (limit : limited)
    (p : Pick X) (τ : Tape n (d n)) (q : Point)
    (out : Output (plan y) (s+time) (some (p,τ,q))) :
    (point q).length ≤ V19BranchProofReport.total A n m₀ w₀ z := by
  obtain ⟨u,H,history,_,eq⟩ := outputs X (setup := U) (Q := branches y)
    (s := s) (t := time) p τ q out
  exact V19BranchProofPadded.length hf C W P A n h sign a b c j cfg t k cut p
    left right u (limit p u H) y history (τ,q) eq

variable (stage : ℕ)
local notation "e" => embed I f n h sign a P A left right
local notation "R" => rel G b (slice e) stage

theorem live {R₀ : Relation (X).recorder.circuit.memory D₀}
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (v : (Schedule (normal := h) c j ctx).Context)
    (small : capacity) (limit : limited)
    (first : Tracks R₀ R id (fun x => Output U s (some x)) U s (beginRun X c j)) :
    Live R₀ R id (plan (target (b := b) c j ctx v)) (s+time)
      (readPrefix X c j ctx (runQueries X c j ctx (rows X c j cfg r₀ (precision_pos _ _ _)) cut) v) := by
  refine prefix_live X c j ctx (runQueries X c j ctx (rows X c j cfg r₀ (precision_pos _ _ _)) cut)
    v (P := branches (target (b := b) c j ctx v)) (t := time) first ?_
    (V19RecordProofSetup.zero G b (slice e) stage)
  intro p q out
  exact V19BranchProofPadded.live hf C W P A n h sign a b c j cfg t k cut p stage
    left right (small p.site) ctx v q (limit p q out)

end
end OwfCommit.V19MiddleProofPlan
