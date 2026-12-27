import OwfCommit.Recording.Controller.Material
import OwfCommit.Hashing.TargetReduction.WidthsPublic
import OwfCommit.Arguments.Initialization.Access

/-!
# Workspace allocation for root estimation and repair

Both workspace widths and the common allocation are computed uniformly. The allocation can
meet any lower bound computable in polynomial time. The family implements estimation and
repair for valid root requests within the packet length limit.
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


abbrev elapsed (x : X) := 12*(UniformEstimateCutoff.pairs (m x)+1)+7

abbrev slot (j g : X → ℕ) (x : X) :=
  TrialWireValid.start (p := width a.sender (n x)) rfl (j x) (g x)

include hf C W H R N M in
theorem family {threshold : X → ℕ} (lower : Num r u threshold) :
    ∃ j g k : X → ℕ, Num r u j ∧ Num r u g ∧ Num r u k ∧ (∀ x, threshold x ≤ k x) ∧
      Nonempty (RecorderControllerRoot.Family S (fun _ => id) L (slot a n j g) r u b k
        (elapsed I f q a n)) := by
  obtain ⟨B,v,w,P,T,A,V⟩ := material I f q a n h L hf C W H R N M
  obtain ⟨j,g,J,G,after⟩ := RecorderControllerProgram.budget B A H R
  obtain ⟨upper,U,enough⟩ := after J G (fun _ => le_rfl) (fun _ => le_rfl)
  have two := number H 2
  have left := times H two (plus H J two)
  have right := times H two (plus H G two)
  let k x := threshold x + upper x + (2*(j x+2)+2*(g x+2))
  have K : Num r u k := plus H (plus H lower U) (plus H left right)
  have fit : Allocation B j g k := by
    refine ⟨fun x => enough x _ ?_,?_,?_⟩
    · unfold k; omega
    · intro x; unfold k; omega
    · intro x; unfold k; omega
  have sizes := data I f q a C W H N
  have clocks := widths I f q a C W H N
  exact ⟨j,g,k,J,G,K,fun x => by unfold k; omega,
    ⟨service I f q a n h L P T A V M clocks.precision sizes.width clocks.pairs J G K fit⟩⟩

end
end OwfCommit.RecorderControllerPhysical
