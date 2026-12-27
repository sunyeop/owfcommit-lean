import OwfCommit.Recording.ResponseSampler.Machine
import OwfCommit.Hashing.TargetReduction.Select
import OwfCommit.Recording.Controller.PaddedClock
import OwfCommit.Recording.Controller.PaddedLimits
import OwfCommit.Recording.Controller.Control

/-! Uniform register widths, periods and terminal postprocessing for the concrete sender. -/
namespace OwfCommit.ResponseSamplerPhysical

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
local notation "precAt" => precision (d := d) I q a
local notation "normalAt" => fun x : Domain I N => normal I f (size x) (large.trans x.property)
local notation "pos" => fun x : Domain I N => OwfCommit.PublicModel.positive I f ((normalAt) x)


include C W in
theorem slots : Num size message (fun x : Domain I N => (Q x).W) := by
  obtain ⟨fit,N₀,_⟩ := input C N
  exact numEq (TargetReductionSchedule.slots f C W a.bindingExponent fit N₀)
    (fun x => (TargetReductionRequest.power I f interpreter (native I f) q a
      (size x) (large.trans x.property)).symm)

include C in
theorem memoryCode : Num size message (span U) := by
  obtain ⟨fit,N₀,_⟩ := input C N
  have dim := (SenderCircuitUniform.sizes A fit N₀).1
  exact plus fit (plus fit (plus fit dim U.left) (number fit 2)) (plus fit U.right (number fit 2))

theorem period : Num size message (fun x => ResponseSamplerEngine.period (machine U B x)) := by
  obtain ⟨fit,_,_⟩ := input C N
  have count := slots (C := C) (W := W) (q := q) (a := a) (large := large)
  have one := number fit 1
  have post := plus fit one (plus fit (times fit count (plus fit U.estimate U.repair)) U.estimate)
  exact plus fit (plus fit U.pre one) post

variable {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (p : Y → Domain I N) (c : ∀ y, Component I f (size (p y)))
    (j : ∀ y, Repetition I f (size (p y)))
    (G₀ : Access size message s v p)
    (C₀ : Num s v (fun y => (c y).val)) (J₀ : Num s v (fun y => (j y).val))

include G₀ C₀ J₀ in
theorem readout :
    Readout s v I f (fun y => size (p y)) (fun _ => 6) (fun _ => id)
      (D := fun y => (Q (p y)).circuit)
      (fun y => (machine U B (p y)).terminal (c y) (j y)) := by
  have N₀ := G₀.get (input C N).2.1
  have copyCode := TargetReductionSelect.component f C W (c := c) (j := j) G₀.fit N₀ C₀ J₀
  constructor
  intro Z z w l tape x entry t ctrl G₁ T X E H L
  exact SenderMemoryExtended.serves hf C W A
    (fun i => copy I f (size (p (l i))) (c (l i)) (j (l i)))
    tape x entry t ctrl (fun _ => a.orientation) (fun i => (pos) (p (l i)))
    (fun _ => 0) (fun i => U.j (p (l i))) (fun i => U.g (p (l i))) G₁.fit
    (G₁.get N₀) (G₁.get copyCode) T X E H L (literal G₁.fit [a.orientation])
    (G₁.get (G₀.get U.width)) (G₁.get (G₀.get U.left)) (G₁.get (G₀.get U.right))

end
end OwfCommit.ResponseSamplerPhysical
