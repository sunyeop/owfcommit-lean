import V19JobProofUniform
import V19JobProofSource
import V19TargetProofSelect
import V19TagProofArithmetic

/-! Absolute clocks and controller durations for the source jobs on
either side of a selected slot. All lengths are generated in unary. -/
namespace OwfCommit.V19JobProofEndpoint

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19ProtectedMiss (sitesAt)
open V19SelectedSourceIH (copyStart)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19FlowProofPlan (Bounded)
open V19JobProof (plan bounded)
open V19JobProofSource (selected resumed)
open V19TailProofCode (Point point)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (A : Program)
    (I : Index F) (f : FunctionFamily d) (n k : ℕ)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (site : Fin (sitesAt I f n))

local notation "m" => pivots n (d n)
local notation "w" => output n 0

def pre (q : Point) :=
  plan A n k (V19Abort.rule I.wire f) (copyStart I.wire f n i) m w site.val (some q)

def post (q : Point) :=
  plan A n k (V19Abort.rule I.wire f) (resumed I f n i site) m w
    (sitesAt I f n - (site.val+1)) (some q)

def preTicks := site.val * (m*3)
def postTicks := (sitesAt I f n - (site.val+1)) * (m*3)

theorem pre_bounded (q : Point) (bound : A.gates.fuel n ≤ k) (cap : w+m ≤ k) :
    Bounded (pre A I f n k i site q) (preTicks I f n site) :=
  bounded A n k _ _ m w _ _ bound cap

theorem post_bounded (q : Point) (bound : A.gates.fuel n ≤ k) (cap : w+m ≤ k) :
    Bounded (post A I f n k i site q) (postTicks I f n site) :=
  bounded A n k _ _ m w _ _ bound cap
end

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19RoutineProofLoop (septenary)
open V19RoutineProofSum (logTwo)
open V19RoutineProofRelease (literal)
open V19HonestProofCompute (bound7 out)
open V19HonestProofPrograms (build)
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves)
open V19TargetProofSchedule (Num)
open V19MarkedDecomposition (componentCopies)

variable {X : Type} {r n k : X → ℕ} {u : X → Word} {q : X → Point}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {site : ∀ x, Fin (sitesAt I f (n x))}

local notation "S" => V19Grid.schedule I.wire f

include C W

theorem sites (f : FunctionFamily d) (input : Fits r u) (N : Num r u n) :
    Num r u (fun x => sitesAt I f (n x)) :=
  times input (plus input (build f C W input N).root (number input 1))
    (septenary input (logTwo input N) (bound7 input N))

theorem start (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => copyStart I.wire f (n x) (i x)) :=
  times input J (build f C W input N).span

theorem offset (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (P : Num r u (fun x => (site x).val)) :
    Num r u (fun x => selected I f (n x) (i x) (site x)) :=
  plus input (start C W input N J)
    (times input P (times input (number input 2) (V19TagProof.pivots_code input N
      (V19RoutineProofWidth.invoke W input N))))

theorem clocks (input : Fits r u) (N : Num r u n) (P : Num r u (fun x => (site x).val)) :
    Num r u (fun x => preTicks I f (n x) (site x)) ∧
    Num r u (fun x => postTicks I f (n x) (site x)) := by
  have T := times input (V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N))
    (number input 3)
  have B := minus input (sites C W f input N) (plus input P (number input 1))
  exact ⟨times input P T,times input B T⟩

include hf

theorem pre_serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (J : Num r u (fun x => (i x).val)) (P : Num r u (fun x => (site x).val))
    (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => pre A I f (n x) (k x) (i x) (site x) (q x))
      (fun x => preTicks I f (n x) (site x)) (fun _ => encode point) :=
  V19JobProofUniform.serves hf C W A (q := fun x => some (q x)) input N K (start C W input N J)
    (V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N))
    (out input N (number input 0)) P (V19CircuitProofPacket.cat input (literal input [true]) Q)

theorem post_serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (J : Num r u (fun x => (i x).val)) (P : Num r u (fun x => (site x).val))
    (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => post A I f (n x) (k x) (i x) (site x) (q x))
      (fun x => postTicks I f (n x) (site x)) (fun _ => encode point) := by
  have M := V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N)
  have B := minus input (sites C W f input N) (plus input P (number input 1))
  have O := plus input (offset C W input N J P) (times input (number input 2) M)
  exact V19JobProofUniform.serves hf C W A (q := fun x => some (q x)) input N K O M
    (out input N (number input 0)) B (V19CircuitProofPacket.cat input (literal input [true]) Q)

theorem both {c : ∀ x, Fin ((S).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((S).repetitionsPred (n x)+1)}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (P : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x))) :
    let idx := fun x => componentCopies S (n x) (c x) (j x)
    Serves r u (fun x => pre A I f (n x) (k x) (idx x) (site x) (q x))
      (fun x => preTicks I f (n x) (site x)) (fun _ => encode point) ∧
    Serves r u (fun x => post A I f (n x) (k x) (idx x) (site x) (q x))
      (fun x => postTicks I f (n x) (site x)) (fun _ => encode point) := by
  have J := V19TargetProofSelect.component f C W (c := c) (j := j) input N D B
  exact ⟨pre_serves hf C W A input N K J P Q,post_serves hf C W A input N K J P Q⟩

end
end OwfCommit.V19JobProofEndpoint
