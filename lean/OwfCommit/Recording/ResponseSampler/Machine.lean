import OwfCommit.Recording.ResponseSampler.Resolve
import OwfCommit.Recording.ResponseSampler.Allowance
import OwfCommit.Recording.ResponseSampler.Placement
import OwfCommit.Extraction.SenderMemory.Extended

/-! The measured responder operates on one padded sender register and has a bounded terminal readout. -/
namespace OwfCommit.ResponseSamplerMachine

open PublicHashKey (Index)
open ResponseSamplerFlow (Case size message)
open ResponseSamplerTrial (supplied)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff normal)
open RecorderControllerConcrete (parameters)
open RecorderControllerNative (Routines Operational Pieces)
open RecorderControllerGauges (Gauges)
open ResponseSamplerData (Access)
open PooledInverterInstrument (Component)
open StackProgramCode (Word)
open TrialSubspace (Run)
open PublicTheorem (protocol)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule
open ResponseSamplerEngine (Engine)
open ResponseSamplerUniform (Uniform)
open ResponseSamplerBounded (BoundedEngine)
open ResponseSamplerRoutines (Domain)
open TargetReductionRequest (Realization recorder)
open ResponseSamplerTrial (assign)
open ResponseSamplerWidth (suppliedCode)
open IndexedWireHash (Code)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open WordAlgorithmCalc (Computes Fits)
open NormalizationInput (inputs)
open HonestImplementationWidth (polynomial)
open SenderMemoryDilation (native)
open ResponseSamplerRoutines (source precision memory embedding)
open ResponseSamplerPlacement (Installation)
open ResponseSamplerResolve (device)
open ResponseSamplerAllowance (Enough)
open ResponseSamplerDriver (Record)
open ResponseSamplerEngine (copy)
open RecorderControllerNative (slice)
open RecorderControllerPadded (operations setup)
open ResponseSamplerDispatch (codec)
open ResponseSamplerSafe (Safe)
open BranchExecution (answerAt)
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.TrialDilation.memory_positive from OwfCommit.Recording.Estimates.TrialDilation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    {I : Index F} {f : FunctionFamily d} {hf : Secure f} {C : Code I} {W : WidthCode d}
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
    {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x))

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P" => protocol I.wire f
local notation "A" => a.sender
local notation "G" => source I f a large
local notation "Q" => device I f q a large
local notation "D" => precision (d := d) I q a
local notation "normalAt" => fun x : Domain I N => normal I f (size x) (large.trans x.property)
local notation "pos" => fun x : Domain I N => OwfCommit.PublicModel.positive I f ((normalAt) x)

abbrev span (x : Domain I N) := memory I a x (U.j x) (U.g x)

def machine (x : Domain I N) : Engine (Q x) (span U x) (U.k x) where
  setup := setup (size x) A (U.j x) (U.g x) (U.k x)
  start := 1
  operations := operations I f (size x) ((normalAt) x) a.orientation a.bindingExponent P A
    (D x) (U.j x) (U.g x) (B x).gates (U.machines x)
  terminal c j tape y entry t ctrl :=
    SenderMemoryExtended.plan hf C W A (size x) (copy I f (size x) c j) tape y entry t ctrl
      a.orientation ((pos) x) 0 (U.j x) (U.g x) (U.k x)
  finish := 6

theorem safe (x : Domain I N) (c : Component I f (size x)) {b : ℕ}
    (H : ResponseSamplerCost.Budget I f A (size x) (Q x).W b) :
    Safe (RecorderControllerDriver.driver (Q x) c (machine U B x).operations)
      (codec I f (size x) (Q x).W (Q x).circuit id) S R (size x) b := by
  let V := RecorderControllerPadded.pieces I f (size x) ((normalAt) x) a.orientation
    a.bindingExponent P A (D x) (U.j x) (U.g x) (B x).gates (U.machines x)
  constructor
  · refine ⟨H.traffic,fun m => (RecorderControllerCodec.encode_length m).le.trans H.table,
      Nat.zero_le _,?_⟩
    intro t tr ctrl h e eq
    have L := MeasuredProgramExtend.output (U.j x) (U.g x)
      (SenderCircuitPlan.send A (size x) (U.k x) t tr ctrl)
    exact (SenderCircuitPlan.lengths A (size x) (U.k x) P t tr ctrl h
      (m := e.1) (next := e.2) ((congrFun L h).symm.trans eq)).2.trans H.observer
  · intro t _ y _
    exact RecorderControllerNative.capture_bound (G x) (D x) V c t y.1 y.2.1 y.2.2
  · intro t _ y _
    exact (V.ordinary t y.1 y.2.1).bound
  · intro t _ y _ _ e _
    exact RecorderControllerNative.post_bound (G x) (D x) V c t y.1 e.1 e.2.1 e.2.2

theorem bounded (x : Domain I N) : BoundedEngine (machine U B x) := by
  constructor
  · exact RecorderControllerPadded.setup_bound (size x) A (U.j x) (U.g x) (B x).gates
  · intro c
    obtain ⟨b,H,L⟩ := (B x).final
    refine ⟨_,b,safe U B x c H,?_⟩
    intro j tape y entry z valid
    obtain ⟨T,J,K⟩ := valid z rfl
    let last : ResponseSamplerCost.Last I f (size x) b :=
      ⟨copy I f (size x) c j,tape,y,entry,z.1,z.2.1,a.orientation,((pos) x),T,J,K⟩
    exact SenderMemoryExtended.bounded hf C W A (size x) (copy I f (size x) c j)
      tape y entry z.1 z.2.1 a.orientation ((pos) x) 0 (U.j x) (U.g x) (L last)



end
end OwfCommit.ResponseSamplerMachine
