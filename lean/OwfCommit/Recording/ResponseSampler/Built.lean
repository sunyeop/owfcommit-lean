import OwfCommit.Recording.ResponseSampler.PhysicalController
import OwfCommit.Recording.ResponseSampler.Certified
import OwfCommit.Hashing.TargetReduction.Measured
import OwfCommit.Recording.ResponseSampler.Endpoint

/-! Allocate the common cost bound and obtain the physical fixed-input response law. -/
namespace OwfCommit.ResponseSamplerBuilt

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
open TargetReductionRequest (recorder)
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
open ResponseSamplerMachine (machine span)
open ResponseSamplerPath (Readout)
open ResponseSamplerController (Controller)
open RecorderControllerUniform (Reads)
open RecorderControllerDriver (driver)
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)
open WordAlgorithmRelease (literal)
open WordAlgorithmSum (numEq)
open ResponseSamplerAllowance (Enough)
open ResponseSamplerData (Serves)
open PooledInverterInstrument (Repetition)
open ResponseSamplerResolve (input)
open ResponseSamplerPhysical (slots)
open ResponseSamplerPhysicalController (uniform)
open TargetReductionMeasured (Realization)
open ResponseSamplerPlacement (Available)
open ResponseSamplerCertified (faithful)
open ResponseSamplerMachine (bounded)
open ResponseSamplerChecked (live)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    {I : Index F} {f : FunctionFamily d} (hf : Secure f) (C : Code I) (W : WidthCode d)
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}

include hf C W

theorem built {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x)) :
    Nonempty (Realization I f interpreter (native I f) q a) := by
  obtain ⟨_,N₀,V⟩ := input C N
  have spec := ResponseSamplerUniform.spec (feed := assign I) (arg := fun x => x.val.2)
    (uniform U B) hf C W (ResponseSamplerCompute.challenge C) V a.bindingExponent
    (fun x => TargetReductionRequest.power I f interpreter (native I f) q a
      (size x) (large.trans x.property)) N₀ (bounded U B)
  refine ⟨⟨N,large,span U,U.k,machine U B,?_,spec⟩⟩
  intro x b y
  exact live (machine U B x) (TargetReductionRequest.power I f interpreter (native I f) q a
    (size x) (large.trans x.property))
    (TargetReductionRealize.challenge (I := I) (assign I) x) (faithful U B x) b y

theorem realization (H : Available I f q a) :
    Nonempty (Realization I f interpreter (native I f) q a) := by
  obtain ⟨N,large,place⟩ := H
  obtain ⟨fit,N₀,_⟩ := input C N
  have K := slots (C := C) (W := W) (q := q) (a := a) (large := large)
  obtain ⟨floor,F₀,enough⟩ := ResponseSamplerAllowance.room hf C W a.sender fit N₀ N₀ K
  obtain ⟨U⟩ := place floor F₀
  exact built hf C W U (fun x => (enough x).mono (U.fits x))

theorem runs (H : Available I f q a) :
    ResponseSamplerMix.Runs I
      (UniformCollisionRegistration.compileRequest I f interpreter (native I f) q a)
      (assign I) :=
  TargetReductionMeasured.runs I f interpreter (native I f) q a C
    (Classical.choice (realization hf C W H))

/-- The generated sampler applies uniformly to all classical keys, targets and final tests. -/
theorem samplable (H : Available I f q a) :
    ResponseSamplerLaw.Samplable
      (UniformCollisionBackend.index I
        (UniformCollisionRegistration.compileRequest I f interpreter (native I f) q)) a :=
  ResponseSamplerEndpoint.ofRuns
    (compile := UniformCollisionRegistration.compileRequest I f interpreter (native I f) q)
    (A := a) C (runs hf C W H)

end
end OwfCommit.ResponseSamplerBuilt
