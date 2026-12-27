import OwfCommit.Recording.ParentCircuit.DeviceBudget
import OwfCommit.Recording.SourceCircuit.Bind
import OwfCommit.Circuits.AdaptiveTrials.TrialStart
import OwfCommit.Extraction.TerminalLift.Source
import OwfCommit.Recording.Controller.Routines
import OwfCommit.Recording.Controller.Concrete

/-! Tag the fine outcome register of an exact source plan without
changing the pullback on any retained-bank observable. -/

namespace OwfCommit.ParentCircuitDevice

open ClassicalInteraction PublicHashKey IndexedWireHash
open SenderMachine (width)
open FairTapeMachine (WidthCode)
open StackProgramCode (Word)
open RootCircuitScheduled (count)
open ParentCircuit (room)
open TargetReductionSchedule (Num)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmHistory (History)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n a b j g L B k l q : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : SenderMachine.Program)
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {sign : X → Bool}

open RecorderControllerConcrete (parameters)
open TerminalLiftSource (source bank)
open TrialWireValid (start)
open HeavyFreshTrial (Opened)
open TrialSubspace (Run)
open TrialSubspace.Bank (Factors)
open AdaptiveTrialData (Device Built Tagged)
open ResponseSamplerData (Serves)
open RepairOperation (Exact)

attribute [local irreducible] RepairOperation.ipull HeavyFreshTrial.fresh
  CommonPhysicalRoot.masks RootRepairGate.callback RootTerminalEstimate.estimateAt
  PublicModelSchedule.trials FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  TerminalLiftSource.root TerminalLiftSource.trial

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "G₀" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P₀ H)
local notation "e₀" => (fun x => start (p := width H (n x)) rfl (j x) (g x))

theorem tag {clock : X → ℕ}
    (P : ∀ x, Run (Opened I f (n x)) (2^(width H (n x) + j x + 2 + (g x+2))) (k x) (clock x))
    (code : ∀ x, Opened I f (n x) → Bits (q x)) (input : Fits r u) (R : Num r u r)
    (N : Num r u n) (left : Num r u j) (right : Num r u g) (K : Num r u k)
    (time : Num r u clock) (Q : Num r u q) (bits : ∀ x, q x ≤ k x)
    (serves : Serves r u (fun x => (P x).plan) clock (fun x y => List.ofFn (code x y)))
    (ok : ∀ x, Exact (e₀ x) (P x).plan (clock x) (source (G₀ x) (b x) (i x) (t x) (c x))) :
    ∃ D : ∀ x, Device (width H (n x)) (q x), Built r u D ∧ ∀ x,
      ∃ J, Factors (bank (G₀ x)) J (RecorderControllerNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  obtain ⟨D,built,tagged⟩ := AdaptiveTrialStart.compile (p := fun x => width H (n x))
    (j := j) (g := g) (fun x => (P x).plan) code input R
    (SenderCircuitUniform.sizes H input N).1 left right K time Q bits
    (fun x => (P x).bound) serves
  refine ⟨D,built,?_⟩
  intro x
  exact ⟨_,SourceCircuit.refine_trial (e₀ x)
    (TerminalLiftSource.installed (G₀ x) (b x) (i x) (t x) (c x)) (ok x),tagged x rfl _ (ok x)⟩

end
end OwfCommit.ParentCircuitDevice
