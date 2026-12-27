import OwfCommit.Recording.ResponseSampler.Physical

/-! Construct the uniform controller from the installed source and repair operations. -/
namespace OwfCommit.ResponseSamplerPhysicalController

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
open ResponseSamplerPhysical (slots memoryCode period readout)
open RecorderControllerPadded (pieces ordinary)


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


variable {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (p : Y → Domain I N) (c : ∀ y, Component I f (size (p y)))
    (j : ∀ y, Repetition I f (size (p y)))
    (G₀ : Access size message s v p)
    (C₀ : Num s v (fun y => (c y).val)) (J₀ : Num s v (fun y => (j y).val))



include G₀ C₀ in
theorem controller :
    Controller s v I f (fun y => size (p y)) (fun y => (Q (p y)).W)
      (D := fun y => (Q (p y)).circuit) (fun _ => id)
      (fun y => driver (Q (p y)) (c y) (machine U B (p y)).operations) := by
  have N₀ := G₀.get (input C N).2.1
  have count := G₀.get (slots (C := C) (W := W) (q := q) (a := a) (large := large))
  have dim := (SenderCircuitUniform.sizes A G₀.fit N₀).1
  have K := G₀.get U.width
  have F₀ := (IndexedHashCircuitEval.widths C G₀.fit N₀).2.1
  have left := G₀.get U.left
  have right := G₀.get U.right
  have L := G₀.get U.estimate
  have Z := G₀.get U.repair
  let V := fun y => pieces I f (size (p y)) ((normalAt) (p y)) a.orientation
    a.bindingExponent P A (precAt (p y)) (U.j (p y)) (U.g (p y))
    (B (p y)).gates (U.machines (p y))
  have gauges := U.gauges p c G₀ C₀
    (fun y => ordinary (size (p y)) A (U.j (p y)) (U.g (p y)) (B (p y)).gates)
  have active := RecorderControllerGauges.reads (fun y => G (p y)) c V
    (fun _ => id) (G₀.get (memoryCode (C := C) U)) K F₀ count L Z gauges
  refine ⟨G₀.fit,N₀,count,?_,literal G₀.fit [],?_⟩
  · exact RecorderControllerPadded.clock (I := I) (f := f)
      (n := fun y => size (p y)) (k := fun y => U.k (p y))
      (h := fun y => (normalAt) (p y)) (sign := fun _ => a.orientation)
      (j := fun y => U.j (p y)) (g := fun y => U.g (p y))
      (a := fun _ => a.bindingExponent) (b := fun y => precAt (p y))
      (s := fun y => U.s (p y)) (l := fun y => U.l (p y)) (z := fun y => U.z (p y))
      P A (fun y => (B (p y)).gates) c (fun y => U.machines (p y))
      C W G₀.fit N₀ C₀ K dim left right (G₀.get U.pre) L Z count active
  · exact RecorderControllerPadded.limits (I := I) (f := f)
      (n := fun y => size (p y)) (k := fun y => U.k (p y))
      (h := fun y => (normalAt) (p y)) (sign := fun _ => a.orientation)
      (j := fun y => U.j (p y)) (g := fun y => U.g (p y))
      (a := fun _ => a.bindingExponent) (b := fun y => precAt (p y))
      (s := fun y => U.s (p y)) (l := fun y => U.l (p y)) (z := fun y => U.z (p y))
      P A (fun y => (B (p y)).gates) c (fun y => U.machines (p y))
      hf C W G₀.fit N₀ count

theorem uniform : Uniform size message (fun _ => id) (machine U B) := by
  obtain ⟨fit,N₀,_⟩ := input C N
  have dim := (SenderCircuitUniform.sizes A fit N₀).1
  refine ⟨fit,N₀,memoryCode (C := C) U,U.width,number fit 1,period U B,
    number fit 1,number fit 6,RecorderControllerPadded.initial (k := U.k) A fit N₀ dim U.left U.right,?_⟩
  intro Y s v p c j G₀ C₀ J₀
  exact ⟨controller U B p c G₀ C₀,readout U B p c j G₀ C₀ J₀⟩

end
end OwfCommit.ResponseSamplerPhysicalController
