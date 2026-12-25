import V19TargetProofWidthsPublic
import V19ResponderProofLabel
import V19HashProofEval
import V19HeavyInstalledEstimate

/-! Uniform size and site data for both local measurements. Recovering a component from its copy uses the public repetition count. -/
namespace OwfCommit.V19TargetProofInputs

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19TargetProofSchedule (Num repetitions)
open V19TargetProofWidthsPublic (count fingerprint)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter)

local notation "S" => V19Grid.schedule I.wire f

structure Inputs (r : X → ℕ) (u : X → Word) (n : X → ℕ) : Prop where
  copies : Num r u (fun x => (S).copies.count (n x))
  label : Num r u (fun x => V19ResponderProofLabel.width (n x) (count d q a (n x)))
  width : Num r u (fun x => F.width (n x))
  component : ∀ i : ∀ x, Fin ((S).copies.count (n x)),
    Num r u (fun x => (i x).val) →
      Num r u (fun x => (V19HeavyInstalledEstimate.component I f (n x) (i x)).val)

theorem data (C : Code I) (W : WidthCode d) (H : Fits r u) (N : Num r u n) :
    Inputs I f q a r u n := by
  have B := (fingerprint d q a W H N).1
  have T := V19HonestProofCompute.out H N (number H 0)
  refine ⟨(V19HonestProofPrograms.build f C W H N).count,
    plus H (plus H T B) (number H 1),(V19HashProofEval.widths C H N).2.1,?_⟩
  intro i A
  exact V19RoutineProofSum.floor H A (repetitions f C W H N)

end
end OwfCommit.V19TargetProofInputs
