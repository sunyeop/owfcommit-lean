import OwfCommit.Extraction.QuerySuffix.Run
import OwfCommit.Recording.Construction.Bound
import OwfCommit.Recording.Controller.Concrete

/-! A prefix producing a selected public transcript can use the same
terminal clock for every completion. A length bound is needed only
for values actually returned at the prefix boundary. -/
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
attribute [local irreducible] ProtocolGrid.schedule RecorderConstructionTag.tagged
  QuerySuffixRun.run MeasuredProgramPlan.Bounded RecorderConstructionSupport.Output

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

variable {n : ℕ} (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : Program) (b k left right : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "G" => parameters I f n h sign a P A
local notation "X" => (((G).setup b).input b).native
local notation "D₀" => dim A n left right
local notation "end₀" => Pick X → Tape n (d n) → Point → Plan (Option (Bits n)) D₀ k
local notation "first₀" => Plan (Option (Completed X)) D₀ k

variable (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))

def after (E : end₀) : Terminal X D₀ k :=
  fun z => QuerySuffixRun.run A I f n k left right i z.1.site z.2.2 (E z.1 z.2.1)

def run (M : first₀) (s : ℕ) (E : end₀) := tagged X M s (after h sign a P A b k left right i E)

def Short (M : first₀) (s z : ℕ) : Prop :=
  ∀ (p : Pick X) (τ : Tape n (d n)) (q : Point), Output M s (some (p,τ,q)) → (point q).length ≤ z

theorem bounded (M : first₀) (s : ℕ) (E : end₀) {z t : ℕ}
    (first : Bounded M s)
    (short : Short h sign a P A b k left right M s z)
    (fuel : A.gates.fuel n ≤ k)
    (cap : ThresholdParameters.output n 0 + TreeSourceExtraction.pivots n (d n) ≤ k)
    (last : ∀ p τ x, (point x).length ≤ limit A I f n z → Bounded (E p τ x) t) :
    Bounded (run h sign a P A b k left right i M s E) (s+(ticks I f n+t)) := by
  refine RecorderConstructionBound.tagged_size X
    (P := M) (s := s) (t := ticks I f n+t)
    (E := after h sign a P A b k left right i E) first ?_
  intro out hit
  exact QuerySuffixRun.bounded A I f n k left right i out.1.site out.2.2
    (E out.1 out.2.1) (short out.1 out.2.1 out.2.2 hit) fuel cap (last out.1 out.2.1)

end
end OwfCommit.TaggedChallenge
