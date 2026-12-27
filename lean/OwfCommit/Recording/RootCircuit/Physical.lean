import OwfCommit.Recording.RootCircuit.Device
import OwfCommit.Recording.RootCircuit.Public
import OwfCommit.Recording.RootCircuit.Bound
import OwfCommit.Model.PhysicalSender
import OwfCommit.Extraction.SenderMemory.Dilation
import OwfCommit.Circuits.ControllerBounds.Guard

/-! Coherent physical implementation of the selected root trial.
The saved result consists of the presence bit and all public word bits. -/
namespace OwfCommit.RootCircuitPhysical

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open ResponseSamplerData (Serves Access)
open ResponseSamplerOption (encode)
open TrialSubspace (Run)
open RootCircuitTrial (trial length tail)
open RootCircuitContinuation (after_serves terminal_serves)
open GuessCircuitPrefix (Place step span)
open SenderMachine (memory width interpreter)
open PublicHashKey (Index)
open KeyInjection (Tape)
open TrialDilation (destination)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local irreducible] ProtocolGrid.schedule
variable {X : Type} {r k n l : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : SenderMachine.Program)


  {t : X → Transcript} {m c : X → Message}
  (sign : X → Bool) (a : X → ℕ)

open RootCircuitGuard (gated)
open RootCircuitInstalled (eligible)
open RootCircuitDevice (Captured)
open AdaptiveTrialData (Device Built)
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open TrialSubspace.Emit (cellCode)
open RepairOperation (Exact)
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

local notation "S₀" => ProtocolGrid.schedule I.wire f
local notation "R₀" => ExchangeGrammar.rule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A
local notation "U₀" => SenderMemoryDilation.implementation P₀ A

abbrev setup (A : SenderMachine.Program) (n : ℕ)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ) :=
  PhysicalSender.parameters I f n h sign a
    (interpreter.circuit P₀ A n) (SenderMemoryDilation.implementation P₀ A n)

abbrev active (x : X) :=
  eligible (setup (I := I) (f := f) A (n x) (h x) (sign x) (a x)) (i x) (t x) (m x) (c x)

abbrev target (x : X) :=
  HeavyCommonWorkspace.atPrefix
    (CommonPhysicalRoot.nativeFamily I f (C₀ (n x)) (n x) (h x) (U₀ (n x)) (sign x)
      (OwfCommit.PublicModel.positive I f (h x)))
    (CommonPhysicalRoot.select I f (C₀ (n x)) (n x) (i x) (t x) (m x) (c x))

include hf C W in
theorem check (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (T : History r u t)
    (M : Computes r u m) (U : Computes r u c) :
    Computes r u (fun x => [decide (active (i := i) (h := h) (t := t) (m := m)
      (c := c) A sign a x)]) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have j : Computes r u (digits fun x => PreKeyExecution.boundary S₀ (n x) (i x)) :=
    plus input (times input J cal.span) cal.first
  have own : Fits n (digits n) := WordAlgorithmJoin.fit.mpr (WordAlgorithmGrowth.self _)
  have facts := HonestImplementationPrograms.build f C W own (identity _ _)
  have copies := size own facts.count
  have idx : Poly n (fun x => (i x).val) := copies.mono (fun x => (i x).isLt.le)
  have budget : Poly n (fun x => PreKeyExecution.boundary S₀ (n x) (i x)) :=
    (idx.mul (size own facts.span)).add (size own facts.first)
  have test := ControllerBoundGuard.mask_test hf C W P₀ A input N j budget T M U
  refine WordAlgorithmPredicate.transfer (Q := fun x => active (i := i) (h := h)
    (t := t) (m := m) (c := c) A sign a x) test ?_
  intro x
  change _ ↔ (CommonPhysicalRoot.select I f (C₀ (n x)) (n x)
    (i x) (t x) (m x) (c x)).isSome = true
  simp only [CommonPhysicalRoot.select]
  split <;> rename_i hx <;> simp [hx]

end
end OwfCommit.RootCircuitPhysical
