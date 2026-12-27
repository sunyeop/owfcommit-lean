import OwfCommit.Extraction.TaggedChallenge.Serves
import OwfCommit.Extraction.QuerySuffix.Basic

/-! Assemble a tracked prefix, the remaining public jobs and an exact
checked terminal into the tagged challenge. -/
namespace OwfCommit.TaggedChallenge

open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (Program width)
open HonestSuffixCode (Point point payload)
open MeasuredProgramPlan (Plan Bounded)
open RecorderControllerConcrete (parameters)
open CHVPrefixExecution (Pick Tape)
open QuerySuffixSize (ticks limit)
open QuerySuffixRun (dim)
open RecorderConstructionPrefix (Completed)
open RecorderConstructionTag (Terminal tagged)
open RecorderConstructionSupport (Output)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ResponseSamplerLink.Final
  ResponseSamplerEmbed.route CHVSharedTerminal.checkedProgram RepairOperation.Restricts
  CandidateCheck.focus ResponseSamplerSubset.Tracks CandidateCheck.endpoint
  RecorderConstructionTag.report

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

open RecorderControllerNative (slice)
open RecorderControllerSetup (rel)
open CHVPrefixExecution OperationalPooledCHV
open TrialWireValid (start)
open ResponseSamplerLink (Relation Final)
open ResponseSamplerSubset (Tracks)
open MarkedDecomposition (componentCopies)
open SelectedSourceIH (copyStart)
open RecorderConstructionPrefix (readPrefix)
open InverterInstrument (atTag)
open CandidateCheck (endpoint)

variable {n : ℕ} (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : Program) (b k left right : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "G" => parameters I f n h sign a P A
local notation "X" => (((G).setup b).input b).native
local notation "D₀" => dim A n left right
local notation "end₀" => Pick X → Tape n (d n) → Point → Plan (Option (Bits n)) D₀ k
local notation "first₀" => Plan (Option (Completed X)) D₀ k

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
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
    (cap : ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n) ≤ k)
    (last : ∀ p τ x, (point x).length ≤ limit A I f n z →
      Final R₁ (E p τ x) t (endpoint G b c j ctx v.1 p τ x label₀)) :
    Final R₀ (run h sign a P A b k left right idx M s E)
      (s+(ticks I f n+t)) (atTag X c j ctx K v) := by
  refine RecorderConstructionBound.tagged_final X c j ctx K v
    (P := M) (s := s) (t := ticks I f n+t)
    (E := after h sign a P A b k left right idx E) pre ?_
  intro out hit
  exact QuerySuffix.final h sign a P A b k left right c j ctx v out.1 out.2.1 out.2.2
    (E out.1 out.2.1) (short out.1 out.2.1 out.2.2 hit) fuel cap (last out.1 out.2.1)

end
end OwfCommit.TaggedChallenge
