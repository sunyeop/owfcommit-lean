import OwfCommit.Extraction.JobIntervals.Endpoint

/-! A uniform public clock and output-length allowance for either side
of a selected source. The allowance applies to every measured history,
including histories which do not occur with positive probability. -/
namespace OwfCommit.QuerySuffixSize

open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (Program)
open HonestSuffixCode (Point point)
open ResponseSamplerOption (encode)
open SourceJobEndpoint (pre preTicks post postTicks)
open SourceJobSpace (charge)
open ProtectedMiss (sitesAt)
open TreeSourceExtraction (pivots)
open ThresholdParameters (output)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly)
open WordAlgorithmMul (times)
open TargetReductionSchedule (Num)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section Bound
variable (A : Program) (I : Index F) (f : FunctionFamily d) (n k : ℕ)

local notation "m" => pivots n (d n)
local notation "w" => output n 0

def ticks := sitesAt I f n * (m*3)

def limit (z : ℕ) := z + sitesAt I f n * (m * charge A n m w)

variable (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (site : Fin (sitesAt I f n))

theorem pre_le : preTicks I f n site ≤ ticks I f n :=
  Nat.mul_le_mul_right _ site.isLt.le

theorem post_le : postTicks I f n site ≤ ticks I f n :=
  Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem jobs_length (j count : ℕ) (le : count ≤ sitesAt I f n)
    {q x : Point} {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k))
    (hit : (SourceJob.plan A n k (ExchangeGrammar.rule I.wire f) j m w count (some q)).output h = some x) :
    (point x).length ≤ limit A I f n z := by
  let rule := ExchangeGrammar.rule I.wire f
  have len := SourceJobSpace.limit (some q) (m*3) (SourceJob.block A n k rule j m w)
    count (m*charge A n m w) (fun l _ => SourceJobSpace.span A n k rule
      (PublicTheorem.protocol I.wire f) (j+l*(2*m)) m w) count le_rfl h
  change (encode point ((SourceJob.plan A n k (ExchangeGrammar.rule I.wire f) j m w count
    (some q)).output h)).length ≤ _ at len
  rw [hit] at len
  change (point x).length+1 ≤ (point q).length+1+count*(m*charge A n m w) at len
  apply le_trans (b := (point q).length+count*(m*charge A n m w))
  · omega
  · exact Nat.add_le_add short (Nat.mul_le_mul_right _ le)

theorem pre_length {q x : Point} {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k))
    (hit : (pre A I f n k i site q).output h = some x) : (point x).length ≤ limit A I f n z :=
  jobs_length A I f n k (SelectedSourceIH.copyStart I.wire f n i) site.val site.isLt.le short h hit

theorem post_length {q x : Point} {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k))
    (hit : (post A I f n k i site q).output h = some x) : (point x).length ≤ limit A I f n z :=
  jobs_length A I f n k (SourceJobSource.resumed I f n i site)
    (sitesAt I f n - (site.val+1)) (Nat.sub_le _ _) short h hit

end Bound

variable {I : Index F} (C : Code I) (W : WidthCode d) (A : Program) (f : FunctionFamily d)
    {X : Type} {r n z : X → ℕ} {u : X → Word}

include C W

theorem ticks_code (input : Fits r u) (N : Num r u n) :
    Num r u (fun x => ticks I f (n x)) :=
  times input (SourceJobEndpoint.sites C W f input N)
    (times input (SourceTag.pivots_code input N (WordAlgorithmWidth.invoke W input N))
      (number input 3))

theorem limit_code (input : Fits r u) (N : Num r u n) (Z : Num r u z) :
    Num r u (fun x => limit A I f (n x) (z x)) := by
  have M := SourceTag.pivots_code input N (WordAlgorithmWidth.invoke W input N)
  have L := HonestImplementationCompute.out input N (number input 0)
  have O := (SenderCircuitUniform.sizes A input N).2.2.1
  have B := times input (number input 24)
    (plus input (plus input (plus input O M) L) (number input 1))
  exact plus input Z (times input (SourceJobEndpoint.sites C W f input N) (times input M B))

theorem limit_poly (input : Fits r u) (N : Num r u n) (Z : Poly r z) :
    Poly r (fun x => limit A I f (n x) (z x)) := by
  have M := SourceTag.pivots_code input N (WordAlgorithmWidth.invoke W input N)
  have L := HonestImplementationCompute.out input N (number input 0)
  exact Z.add ((size input (SourceJobEndpoint.sites C W f input N)).mul
    ((size input M).mul (SourceJobUniform.capacity A input N M L)))

end
end OwfCommit.QuerySuffixSize
