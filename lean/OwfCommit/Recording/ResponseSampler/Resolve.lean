import OwfCommit.Recording.ResponseSampler.Routines
import OwfCommit.Recording.ResponseSampler.Uniform
import OwfCommit.Recording.ResponseSampler.Compute

/-! Registration of a concrete measured policy at all normal lengths, with the supplied challenge wire. -/
namespace OwfCommit.ResponseSamplerResolve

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
open ResponseSamplerEngine (Engine Faithful)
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


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    {I : Index F} {f : FunctionFamily d} (hf : Secure f) (C : Code I) (W : WidthCode d)
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}

abbrev device (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N) (x : Domain I N) :=
  recorder I f interpreter (native I f) q a (size x) (large.trans x.property)

include C in
theorem input (N : ℕ) :
    Fits (@size (supplied I) N) message ∧ Num (@size (supplied I) N) message size ∧
    Computes (@size (supplied I) N) message (fun x => List.ofFn x.val.2) := by
  obtain ⟨fit,n,bits⟩ := inputs (polynomial (suppliedCode C))
  let p := fun x : Domain I N => x.val
  exact ⟨fit.restrict p,n.restrict p,bits.restrict p⟩

include hf C W

theorem realization {p k : Domain I N → ℕ}
    {E : ∀ x, Engine (device I f q a large x) (p x) (k x)}
    {g : ∀ x, (device I f q a large x).circuit.Control → Word}
    (U : Uniform size message g E)
    (H : ∀ x, Faithful (E x)) (B : ∀ x, BoundedEngine (E x)) :
    Nonempty (Realization I f interpreter (native I f) q a) := by
  obtain ⟨_,N₀,V⟩ := input C N
  have spec := ResponseSamplerUniform.spec (feed := assign I) (arg := fun x => x.val.2)
    U hf C W (ResponseSamplerCompute.challenge C) V a.bindingExponent
    (fun x => TargetReductionRequest.power I f interpreter (native I f) q a
      (size x) (large.trans x.property)) N₀ B
  exact ⟨⟨N,large,p,k,E,H,spec⟩⟩


end
end OwfCommit.ResponseSamplerResolve
