import V19DeviceProofRoot
import V19PadProofNormalize
import V19RecordProofPhysical
import V19GuessProofQuery
import V19FreshProofRoot
import V19TargetProofWidthsPublic
import V19BootProofAccess

namespace OwfCommit.V19RecordProofPhysical

open ClassicalInteraction Matrix V19GaugeProof
open V19RecordProofRequest (Query Prefix Packed Fresh RootInput cost fuel)
open V19RecordProofProgram (Devices Generates Allocation)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse cell_decoder)
open V19FreshProofSlot (good)
open V19AdaptiveProofTrial (Tagged Built Device)
open V19GuessProofCompile (Emits)
open V19HeavySourceEstimate (estimator)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofRelease
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open V19RecordProofRootKit (Clock Enquiry Board Verifies)
open V19RecordProofConcrete (parameters)
open V19PublicKey (Index)
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open V19PadProofNormalize (Secure)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter width)
open V19CommonPhysicalRoot (select)
open V19PublicTheorem (protocol)
open V19RoutineProofTrace (record)
open V19RecordProofGuard (trace restore compute)
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) (h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    (L : X → ℕ)

local notation "m" => precision I f q a n
local notation "b" => bits d q a n
local notation "c" => counts I f n
local notation "S" => sender I f a n h
local notation "Y" => RequestAt I f n L
local notation "Z" => ResponseAt I f q a n L
local notation "D" => DevicesAt I f q a n L


open V19RecordProofRequest (pack fresh)
open V19TargetProofInputs (data)
open V19TargetProofWidthsPublic (widths)
open V19RoutineProofMul (times)

variable {r : X → ℕ} {u : X → Word} (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Fits r u) (R : Num r u r) (N : Num r u n) (M : Num r u L)

include hf C W H R N M in
theorem material :
    ∃ (B : D) (v : Y → Word) (w : Z → Word),
      Packed r u v ∧ RootInput r u w ∧ Generates B r u v w ∧ Correct I f q a n h L B := by
  have sizes := data I f q a C W H N
  have clocks := widths I f q a C W H N
  have base := V19BootProofAccess.memoryWidth a.sender H N
  have count : Num r u (Clock ∘ m) :=
    plus H (times H (number H 2) (plus H clocks.pairs (number H 1))) (number H 1)
  obtain ⟨v,P⟩ := pack H R M sizes.copies
  obtain ⟨w,T⟩ := fresh R count P
  obtain ⟨A,issued,eq⟩ := V19GuessProofQuery.root I f q a hf C W h H R N P.code

  have U := T.branch.base
  obtain ⟨F₀,built,trial⟩ := V19FreshProofPhysical.available
    (i := fun z : Z => z.q.i) (h := fun z : Z => h z.q.x)
    (t := fun z : Z => z.q.t.val) («m» := fun z : Z => z.q.w.val)
    («c» := fun z : Z => z.q.h.val) (sign := fun _ => a.orientation) hf C W a.sender
    U.fit (U.get R) (U.get N) T.branch.site T.branch.history T.branch.mask
    T.branch.ctrl (literal U.fit [a.orientation])
  obtain ⟨E,gen,ver⟩ := V19RecordProofRootKit.generate P T A F₀ H R
    clocks.precision clocks.pairs base sizes.width issued built
  refine ⟨⟨A,F₀,E⟩,v,w,P,T,gen,⟨?_,?_,ver⟩⟩
  · intro y yes
    exact V19DeviceProof.root_same (S y.x) (b y.x) (A y)
      y.i y.t.val y.w.val y.h.val (eq y) yes
  · intro z
    exact trial z

end
end OwfCommit.V19RecordProofPhysical
