import OwfCommit.Hashing.TargetReduction.WidthsPublic
import OwfCommit.Recording.ResponseSampler.Label
import OwfCommit.Hashing.IndexedCircuit.Eval
import OwfCommit.Recording.HeavySources.InstalledEstimate

/-! Uniform size and site data for both local measurements. Recovering a component from its copy uses the public repetition count. -/
namespace OwfCommit.TargetReductionInputs

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open TargetReductionSchedule (Num repetitions)
open TargetReductionWidthsPublic (count fingerprint)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter)

local notation "S" => ProtocolGrid.schedule I.wire f

structure Inputs (r : X → ℕ) (u : X → Word) (n : X → ℕ) : Prop where
  copies : Num r u (fun x => (S).copies.count (n x))
  label : Num r u (fun x => ResponseSamplerLabel.width (n x) (count d q a (n x)))
  width : Num r u (fun x => F.width (n x))
  component : ∀ i : ∀ x, Fin ((S).copies.count (n x)),
    Num r u (fun x => (i x).val) →
      Num r u (fun x => (HeavyInstalledEstimate.component I f (n x) (i x)).val)

theorem data (C : Code I) (W : WidthCode d) (H : Fits r u) (N : Num r u n) :
    Inputs I f q a r u n := by
  have B := (fingerprint d q a W H N).1
  have T := HonestImplementationCompute.out H N (number H 0)
  refine ⟨(HonestImplementationPrograms.build f C W H N).count,
    plus H (plus H T B) (number H 1),(IndexedHashCircuitEval.widths C H N).2.1,?_⟩
  intro i A
  exact WordAlgorithmSum.floor H A (repetitions f C W H N)

end
end OwfCommit.TargetReductionInputs
