import V19MotionProofUniform
import V19ResponderProofOption

/-! Clock-limited access to the local kernels. -/
namespace OwfCommit.V19MotionProof

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofGrowth
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofMul
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Access Serves)
open V19ResponderProofCompose (thenDo fixed)
open V19ResponderProofOption (encode)
open V19ResponderProofLocal (constant bind)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

def label {l : ℕ} : Option (Fin l) → Word :=
  encode (fun e => digits (fun _ : Unit => e.val) ())

variable {X : Type} {r p k T m l g : X → ℕ} {u : X → Word}
  (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

structure Available (r : X → ℕ) (u : X → Word) : Prop where
  memory : Computes r u (digits p)
  width : Computes r u (digits k)
  count : Computes r u (digits T)
  slots : Computes r u (digits m)
  stopBits : Computes r u (digits fun x => (A x).positionBits)
  slotBits : Computes r u (digits fun x => (A x).slotBits)
  seedBits : Computes r u (digits fun x => (A x).seedBits)
  estimateTime : Computes r u (digits fun x => (A x).estimateTime)
  operationTime : Computes r u (digits fun x => (A x).operationTime)
  estimate : Serves r u (fun x => (A x).estimate) (fun x => (A x).estimateTime) (fun _ => label)
  operation : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (e : ∀ i, Fin (l (a i))) (c : ∀ i, Fin (m (a i))) (z : ∀ i, Fin (g (a i))),
    Access r u s v a → Computes s v (digits fun i => (e i).val) →
    Computes s v (digits fun i => (c i).val) →
    Computes s v (fun i => List.ofFn ((route (A (a i)).seedEq).symm (z i))) →
    Serves s v (fun i => (A (a i)).operation (e i) (c i) (z i))
      (fun i => (A (a i)).operationTime) (fun _ b => [b])

end
end OwfCommit.V19MotionProof
