import V19FinalProofSource
import V19FinalProofNumbers
import V19ParentProofFamily

/-! A guarded physical trial for every short query at the registered
parameters. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19PublicKey V19RecordProofConcrete
open V19FlowProofPlan (Plan Bounded)
open V19FlowProofSpec (record)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19SlotProofValid (start)
open V19ResponderProofLink (Final)
open V19ResponderProofData (Access Serves)
open V19RecordProofBudget (Budget)
open V19TailProofCode (Point point)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19ProtectedMiss (sitesAt)
open V19UniformSender (width)
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19PickProofCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19FiniteGateCompiler.precision
  V19PublicModelSchedule.trials V19MotionProof.ipull


open V19SourceExtraction (fingerprintBits)
open V19ProtectedMiss (indicesAt)
open V19RoutineProofMul
open V19RecordProofProgram (Devices Generates Allocation)
open V19FiniteGateSet (basis)
open V19FinishProof (checkedRead fullAnswer)
open V19ResponderProofLabel (code)
open V19HeavyFreshTrial (Opened)
open V19GaugeProof (sourceAccept Same)
open V19GaugeProof.Bank (Factors)
open V19AdaptiveProofTrialData (Tagged)
open V19HeavySourceEstimate (estimator)


open V19PadProofNormalize (Secure)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RecordProofPhysical (bits)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) {r L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f a.sender a.orientation a.bindingExponent (n x) (bits d q a n x))
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Public D r u L) (tiny : Tiny D L)

include C W H in
theorem parameters_count : Counts D r u :=
  registeredSizes I f q a (n := n) (h := fun x => (D x).normal) (sign := a.orientation)
    (fun x => (D x).G) C W H.fit H.size

include hf C W H tiny in
theorem registered : Nonempty (Factory D r u L) := by
  have S := parameters_count I f q a n D C W H
  refine build D H S hf C W ?_
  intro v w P O
  let x := fun z : Slots D L => z.query.x
  let val := fun z : Slots D L => z.query.val
  have A := P.base.trans O.base
  have V := O.base.get P.input
  obtain ⟨T,U⟩ := V19TailProofCode.fields (q := val) A.fit V
  exact V19ParentProofFamily.build (i := fun z => (D (x z)).copy)
    (t := fun z => (val z).1) (c := fun z => (val z).2)
    (w := fun z => capacity n (bits d q a n) (x z)) I f q a (fun z => n (x z))
    (fun z => (D (x z)).normal) hf C W A.fit (A.get H.scale) (A.get H.size)
    (A.get H.copy) T U (fun z => tiny (x z) (val z) z.query.bound)
    (fields D) (A.get (cells D H S)) (off D H P O) (visible D H P O hf C W)

end
end OwfCommit.V19FinalProof
