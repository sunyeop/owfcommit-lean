import OwfCommit.Extraction.QuerySuffix.Size
import OwfCommit.Circuits.MeasuredPrograms.ExtendCode
import OwfCommit.Recording.ResponseSampler.Mass

/-! All choices of the site have a common clock. The classical output
is the one from exactly the preceding jobs, including at the first site. -/
namespace OwfCommit.QueryPrefix

open ClassicalInteraction PublicHashKey
open SenderMachine (Program width)
open SourceJobEndpoint (preTicks)
open HonestSuffixCode (Point point)
open SelectedSourceIH (copyStart)
open ProtectedMiss (sitesAt)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open MeasuredProgramExtend (extend)
open ResponseSamplerMass (padTo bounded_pad)
open MeasuredProgramPlan (Plan Bounded)
open TrialWireValid (size)
open StackProgramCode (Word)
open WordAlgorithmCalc
open WordAlgorithmGrowth (Poly)
open TargetReductionSchedule (Num)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section Plan
variable (A : Program) (I : Index F) (f : FunctionFamily d) (n k left right : ℕ)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (site : Fin (sitesAt I f n))

abbrev ticks := QuerySuffixSize.ticks I f n
abbrev limit (z : ℕ) := QuerySuffixSize.limit A I f n z

def pre (q : Point) : Plan (Option Point) (size (width A n) left right) k :=
  padTo (extend left right (SourceJobEndpoint.pre A I f n k i site q)) (preTicks I f n site)

theorem bounded (q : Point) (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k) :
    Bounded (pre A I f n k left right i site q) (ticks I f n) :=
  bounded_pad (QuerySuffixSize.pre_le I f n site)
    (MeasuredProgramExtend.bounded left right _
      (SourceJobEndpoint.pre_bounded A I f n k i site q bound cap))

theorem length {q next : Point} {z : ℕ} (short : (point q).length ≤ z)
    (hist : List (Bits k))
    (hit : (pre A I f n k left right i site q).output hist = some next) :
    (point next).length ≤ limit A I f n z :=
  QuerySuffixSize.pre_length A I f n k i site short (hist.take (preTicks I f n site)) hit

end Plan

variable {I : Index F} (C : Code I) (W : WidthCode d) (A : Program) (f : FunctionFamily d)
    {X : Type} {r n z : X → ℕ} {u : X → Word}
include C W

theorem ticks_code (input : Fits r u) (N : Num r u n) : Num r u (fun x => ticks I f (n x)) :=
  QuerySuffixSize.ticks_code C W f input N

theorem limit_code (input : Fits r u) (N : Num r u n) (Z : Num r u z) :
    Num r u (fun x => limit A I f (n x) (z x)) :=
  QuerySuffixSize.limit_code C W A f input N Z

theorem limit_poly (input : Fits r u) (N : Num r u n) (Z : Poly r z) :
    Poly r (fun x => limit A I f (n x) (z x)) :=
  QuerySuffixSize.limit_poly C W A f input N Z

end
end OwfCommit.QueryPrefix
