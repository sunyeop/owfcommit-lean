import OwfCommit.Recording.EstimatorCircuit.Root
import OwfCommit.OneWayness.Normalization.Normalize
import OwfCommit.Recording.Controller.Physical
import OwfCommit.Recording.GuessCircuit.Query
import OwfCommit.Recording.RootCircuit.Root
import OwfCommit.Hashing.TargetReduction.WidthsPublic
import OwfCommit.Arguments.Initialization.Access

/-!
# Generating the root estimator and trial circuits

Encoded requests determine circuits for estimation, trials and verification. The estimator
agrees with the prescribed operation on valid modes, and the trial circuit encodes the
outcome of each requested trial.
-/
namespace OwfCommit.RecorderControllerPhysical

open ClassicalInteraction Matrix TrialSubspace
open RecorderControllerRequest (Query Prefix Packed Fresh RootInput cost fuel)
open RecorderControllerProgram (Devices Generates Allocation)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse cell_decoder)
open RootCircuitSlot (good)
open AdaptiveTrial (Tagged Built Device)
open GuessCircuitCompile (Emits)
open HeavySourceEstimate (estimator)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmRelease
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open RecorderControllerRootKit (Clock Enquiry Board Verifies)
open RecorderControllerConcrete (parameters)
open PublicHashKey (Index)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open LengthNormalization (Secure)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter width)
open CommonPhysicalRoot (select)
open PublicTheorem (protocol)
open WordAlgorithmTrace (record)
open RecorderControllerGuard (trace restore compute)
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) (h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
    (L : X → ℕ)

local notation "m" => precision I f q a n
local notation "b" => bits d q a n
local notation "c" => counts I f n
local notation "S" => sender I f a n h
local notation "Y" => RequestAt I f n L
local notation "Z" => ResponseAt I f q a n L
local notation "D" => DevicesAt I f q a n L


open RecorderControllerRequest (pack fresh)
open TargetReductionInputs (data)
open TargetReductionWidthsPublic (widths)
open WordAlgorithmMul (times)

variable {r : X → ℕ} {u : X → Word} (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Fits r u) (R : Num r u r) (N : Num r u n) (M : Num r u L)

include hf C W H R N M in
theorem material :
    ∃ (B : D) (v : Y → Word) (w : Z → Word),
      Packed r u v ∧ RootInput r u w ∧ Generates B r u v w ∧ Correct I f q a n h L B := by
  have sizes := data I f q a C W H N
  have clocks := widths I f q a C W H N
  have base := ProverInitializationAccess.memoryWidth a.sender H N
  have count : Num r u (Clock ∘ m) :=
    plus H (times H (number H 2) (plus H clocks.pairs (number H 1))) (number H 1)
  obtain ⟨v,P⟩ := pack H R M sizes.copies
  obtain ⟨w,T⟩ := fresh R count P
  obtain ⟨A,issued,eq⟩ := GuessCircuitQuery.root I f q a hf C W h H R N P.code

  have U := T.branch.base
  obtain ⟨F₀,built,trial⟩ := RootCircuitPhysical.available
    (i := fun z : Z => z.q.i) (h := fun z : Z => h z.q.x)
    (t := fun z : Z => z.q.t.val) («m» := fun z : Z => z.q.w.val)
    («c» := fun z : Z => z.q.h.val) (sign := fun _ => a.orientation) hf C W a.sender
    U.fit (U.get R) (U.get N) T.branch.site T.branch.history T.branch.mask
    T.branch.ctrl (literal U.fit [a.orientation])
  obtain ⟨E,gen,ver⟩ := RecorderControllerRootKit.generate P T A F₀ H R
    clocks.precision clocks.pairs base sizes.width issued built
  refine ⟨⟨A,F₀,E⟩,v,w,P,T,gen,⟨?_,?_,ver⟩⟩
  · intro y yes
    exact EstimatorCircuit.root_same (S y.x) (b y.x) (A y)
      y.i y.t.val y.w.val y.h.val (eq y) yes
  · intro z
    exact trial z

end
end OwfCommit.RecorderControllerPhysical
