import V19AfterProofSize
import V19FlowProofExtendCode
import V19ResponderProofMass

/-! All choices of the site have a common clock. The classical output
is the one from exactly the preceding jobs, including at the first site. -/
namespace OwfCommit.V19BeforeProof

open ClassicalInteraction V19PublicKey
open V19UniformSender (Program width)
open V19JobProofEndpoint (preTicks)
open V19TailProofCode (Point point)
open V19SelectedSourceIH (copyStart)
open V19ProtectedMiss (sitesAt)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19FlowProofExtend (extend)
open V19ResponderProofMass (padTo bounded_pad)
open V19FlowProofPlan (Plan Bounded)
open V19SlotProofValid (size)
open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19RoutineProofGrowth (Poly)
open V19TargetProofSchedule (Num)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section Plan
variable (A : Program) (I : Index F) (f : FunctionFamily d) (n k left right : ℕ)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (site : Fin (sitesAt I f n))

abbrev ticks := V19AfterProofSize.ticks I f n
abbrev limit (z : ℕ) := V19AfterProofSize.limit A I f n z

def pre (q : Point) : Plan (Option Point) (size (width A n) left right) k :=
  padTo (extend left right (V19JobProofEndpoint.pre A I f n k i site q)) (preTicks I f n site)

theorem bounded (q : Point) (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k) :
    Bounded (pre A I f n k left right i site q) (ticks I f n) :=
  bounded_pad (V19AfterProofSize.pre_le I f n site)
    (V19FlowProofExtend.bounded left right _
      (V19JobProofEndpoint.pre_bounded A I f n k i site q bound cap))

theorem length {q next : Point} {z : ℕ} (short : (point q).length ≤ z)
    (hist : List (Bits k))
    (hit : (pre A I f n k left right i site q).output hist = some next) :
    (point next).length ≤ limit A I f n z :=
  V19AfterProofSize.pre_length A I f n k i site short (hist.take (preTicks I f n site)) hit

end Plan

variable {I : Index F} (C : Code I) (W : WidthCode d) (A : Program) (f : FunctionFamily d)
    {X : Type} {r n z : X → ℕ} {u : X → Word}
include C W

theorem ticks_code (input : Fits r u) (N : Num r u n) : Num r u (fun x => ticks I f (n x)) :=
  V19AfterProofSize.ticks_code C W f input N

theorem limit_code (input : Fits r u) (N : Num r u n) (Z : Num r u z) :
    Num r u (fun x => limit A I f (n x) (z x)) :=
  V19AfterProofSize.limit_code C W A f input N Z

theorem limit_poly (input : Fits r u) (N : Num r u n) (Z : Poly r z) :
    Poly r (fun x => limit A I f (n x) (z x)) :=
  V19AfterProofSize.limit_poly C W A f input N Z

end
end OwfCommit.V19BeforeProof
