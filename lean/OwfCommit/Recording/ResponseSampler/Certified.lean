import OwfCommit.Recording.ResponseSampler.Machine
import OwfCommit.Recording.ResponseSampler.Checked
import OwfCommit.Extraction.TerminalLift.Installed

/-! Local laws on reachable rows imply the complete measured responder law. -/
namespace OwfCommit.ResponseSamplerCertified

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
open ResponseSamplerMachine (span machine)
open RecorderControllerRestricted (ready seed)
open ResponseSamplerChecked (Faithful)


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


def faithful (x : Domain I N) : Faithful (machine U B x) where
  operation c := ready I f (size x) ((normalAt) x) a.orientation a.bindingExponent P A
    (D x) (U.j x) (U.g x) (B x).gates (U.machines x) c (U.operational x c)
  seed c := seed I f (size x) ((normalAt) x) a.orientation a.bindingExponent P A
    (D x) (U.j x) (U.g x) (B x).gates (U.machines x) c (U.operational x c)
  read c j tape y entry t ctrl :=
    TerminalLift.installed (G x) (D x) (slice (embedding I f a large x (U.j x) (U.g x)))
      ((P).rounds (size x)) (copy I f (size x) c j) (0 : Fin (SenderMachine.memory A (size x)))
      ⟨0,OwfCommit.TrialDilation.memory_positive (Q x).circuit⟩ tape y entry t ctrl _
      (SenderMemoryExtended.final hf C W A (size x) (copy I f (size x) c j) tape y entry t ctrl
        a.orientation ((pos) x) 0 (U.j x) (U.g x) (k := U.k x) (B x).one (B x).width)

end
end OwfCommit.ResponseSamplerCertified
