import V19LateProofServes
import V19AfterProof

/-! Assemble a tracked prefix, the remaining public jobs and an exact
checked terminal into the tagged challenge. -/
namespace OwfCommit.V19LateProof

open ClassicalInteraction
open V19PublicKey (Index)
open V19UniformSender (Program width)
open V19TailProofCode (Point point payload)
open V19FlowProofPlan (Plan Bounded)
open V19RecordProofConcrete (parameters)
open V19CHVPrefixExecution (Pick Tape)
open V19AfterProofSize (ticks limit)
open V19AfterProofRun (dim)
open V19CampaignProofPrefix (Completed)
open V19CampaignProofTag (Terminal tagged)
open V19CampaignProofSupport (Output)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19ResponderProofLink.Final
  V19ResponderProofEmbed.route V19CHVSharedTerminal.checkedProgram V19MotionProof.Restricts
  V19FinishProof.focus V19ResponderProofSubset.Tracks V19FinishProof.endpoint
  V19CampaignProofTag.report

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

open V19RecordProofNative (slice)
open V19RecordProofSetup (rel)
open V19CHVPrefixExecution V19OperationalPooledCHV
open V19SlotProofValid (start)
open V19ResponderProofLink (Relation Final)
open V19ResponderProofSubset (Tracks)
open V19MarkedDecomposition (componentCopies)
open V19SelectedSourceIH (copyStart)
open V19CampaignProofPrefix (readPrefix)
open V19InverterInstrument (atTag)
open V19FinishProof (endpoint)

variable {n : ℕ} (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : Program) (b k left right : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "G" => parameters I f n h sign a P A
local notation "X" => (((G).setup b).input b).native
local notation "D₀" => dim A n left right
local notation "end₀" => Pick X → Tape n (d n) → Point → Plan (Option (Bits n)) D₀ k
local notation "first₀" => Plan (Option (Completed X)) D₀ k

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ} (ctx : PMF (Fin contexts)) (K : Queries ((((parameters I f n h sign a P A).setup b).input b).native) c j ctx)
    (v : (Schedule (normal := h) c j ctx).Context)

local notation "idx" => componentCopies S n c j
local notation "stage" => copyStart I.wire f n idx
local notation "entry" => start (p := width A n) rfl left right
local notation "R₁" => rel G b (slice entry) stage
local notation "label₀" => target (b := b) c j ctx v

theorem final (M : first₀) (s : ℕ) (E : end₀)
    {z t : ℕ} {R₀ : Relation (X).recorder.circuit.memory D₀}
    (pre : Tracks R₀ R₁ id (fun x => Output M s (some x)) M s (readPrefix X c j ctx K v))
    (short : Short h sign a P A b k left right M s z)
    (fuel : A.gates.fuel n ≤ k)
    (cap : V19Parameters.output n 0 + V19SourceExtraction.pivots n (d n) ≤ k)
    (last : ∀ p τ x, (point x).length ≤ limit A I f n z →
      Final R₁ (E p τ x) t (endpoint G b c j ctx v.1 p τ x label₀)) :
    Final R₀ (run h sign a P A b k left right idx M s E)
      (s+(ticks I f n+t)) (atTag X c j ctx K v) := by
  refine V19CampaignProofBound.tagged_final X c j ctx K v
    (P := M) (s := s) (t := ticks I f n+t)
    (E := after h sign a P A b k left right idx E) pre ?_
  intro out hit
  exact V19AfterProof.final h sign a P A b k left right c j ctx v out.1 out.2.1 out.2.2
    (E out.1 out.2.1) (short out.1 out.2.1 out.2.2 hit) fuel cap (last out.1 out.2.1)

end
end OwfCommit.V19LateProof
