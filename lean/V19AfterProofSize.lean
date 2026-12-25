import V19JobProofEndpoint

/-! A uniform public clock and output-length allowance for either side
of a selected source. The allowance applies to every measured history,
including histories which do not occur with positive probability. -/
namespace OwfCommit.V19AfterProofSize

open ClassicalInteraction
open V19PublicKey (Index)
open V19UniformSender (Program)
open V19TailProofCode (Point point)
open V19ResponderProofOption (encode)
open V19JobProofEndpoint (pre preTicks post postTicks)
open V19JobProofSpace (charge)
open V19ProtectedMiss (sitesAt)
open V19SourceExtraction (pivots)
open V19Parameters (output)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly)
open V19RoutineProofMul (times)
open V19TargetProofSchedule (Num)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section Bound
variable (A : Program) (I : Index F) (f : FunctionFamily d) (n k : ℕ)

local notation "m" => pivots n (d n)
local notation "w" => output n 0

def ticks := sitesAt I f n * (m*3)

def limit (z : ℕ) := z + sitesAt I f n * (m * charge A n m w)

variable (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (site : Fin (sitesAt I f n))

theorem pre_le : preTicks I f n site ≤ ticks I f n :=
  Nat.mul_le_mul_right _ site.isLt.le

theorem post_le : postTicks I f n site ≤ ticks I f n :=
  Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem jobs_length (j count : ℕ) (le : count ≤ sitesAt I f n)
    {q x : Point} {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k))
    (hit : (V19JobProof.plan A n k (V19Abort.rule I.wire f) j m w count (some q)).output h = some x) :
    (point x).length ≤ limit A I f n z := by
  let rule := V19Abort.rule I.wire f
  have len := V19JobProofSpace.limit (some q) (m*3) (V19JobProof.block A n k rule j m w)
    count (m*charge A n m w) (fun l _ => V19JobProofSpace.span A n k rule
      (V19PublicTheorem.protocol I.wire f) (j+l*(2*m)) m w) count le_rfl h
  change (encode point ((V19JobProof.plan A n k (V19Abort.rule I.wire f) j m w count
    (some q)).output h)).length ≤ _ at len
  rw [hit] at len
  change (point x).length+1 ≤ (point q).length+1+count*(m*charge A n m w) at len
  apply le_trans (b := (point q).length+count*(m*charge A n m w))
  · omega
  · exact Nat.add_le_add short (Nat.mul_le_mul_right _ le)

theorem pre_length {q x : Point} {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k))
    (hit : (pre A I f n k i site q).output h = some x) : (point x).length ≤ limit A I f n z :=
  jobs_length A I f n k (V19SelectedSourceIH.copyStart I.wire f n i) site.val site.isLt.le short h hit

theorem post_length {q x : Point} {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k))
    (hit : (post A I f n k i site q).output h = some x) : (point x).length ≤ limit A I f n z :=
  jobs_length A I f n k (V19JobProofSource.resumed I f n i site)
    (sitesAt I f n - (site.val+1)) (Nat.sub_le _ _) short h hit

end Bound

variable {I : Index F} (C : Code I) (W : WidthCode d) (A : Program) (f : FunctionFamily d)
    {X : Type} {r n z : X → ℕ} {u : X → Word}

include C W

theorem ticks_code (input : Fits r u) (N : Num r u n) :
    Num r u (fun x => ticks I f (n x)) :=
  times input (V19JobProofEndpoint.sites C W f input N)
    (times input (V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N))
      (number input 3))

theorem limit_code (input : Fits r u) (N : Num r u n) (Z : Num r u z) :
    Num r u (fun x => limit A I f (n x) (z x)) := by
  have M := V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N)
  have L := V19HonestProofCompute.out input N (number input 0)
  have O := (V19SendProofUniform.sizes A input N).2.2.1
  have B := times input (number input 24)
    (plus input (plus input (plus input O M) L) (number input 1))
  exact plus input Z (times input (V19JobProofEndpoint.sites C W f input N) (times input M B))

theorem limit_poly (input : Fits r u) (N : Num r u n) (Z : Poly r z) :
    Poly r (fun x => limit A I f (n x) (z x)) := by
  have M := V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N)
  have L := V19HonestProofCompute.out input N (number input 0)
  exact Z.add ((size input (V19JobProofEndpoint.sites C W f input N)).mul
    ((size input M).mul (V19JobProofUniform.capacity A input N M L)))

end
end OwfCommit.V19AfterProofSize
