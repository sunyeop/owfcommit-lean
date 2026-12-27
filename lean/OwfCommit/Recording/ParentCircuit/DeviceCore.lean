import OwfCommit.Recording.ParentCircuit.DeviceTrial
import OwfCommit.Recording.SourceCircuit.Schedule
import OwfCommit.Recording.ResponseSampler.Outcome

/-! Compile the guarded source and stopped root into one physical
trial.  Its tagged fine outcomes retain the prescribed reference bank. -/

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
open TrialSubspace (duration)
open TrialSubspace.Bank (Factors)
open AdaptiveTrialData (Device Built Tagged)
open ResponseSamplerData (Access)
open ResponseSamplerView (View)
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel

attribute [local irreducible] RepairOperation.ipull HeavyFreshTrial.fresh
  CommonPhysicalRoot.masks RootRepairGate.callback RootTerminalEstimate.estimateAt
  PublicModelSchedule.trials FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  TerminalLiftSource.root TerminalLiftSource.trial ParentCircuitRoot.stop
  ParentCircuitLift.guarded SourceCircuit.appended

local notation "P₀" => PublicTheorem.protocol I.wire f
local notation "G₀" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P₀ H)
local notation "e₀" => (fun x => start (p := width H (n x)) rfl (j x) (g x))

variable (root : RecorderControllerRoot.Family
      (D := fun x => width H (n x) + j x + 2 + (g x+2))
      (fun x => parameters I f (n x) (h x) (sign x) (a x)
        (PublicTheorem.protocol I.wire f) H)
      (fun _ => id) L (fun x => start (p := width H (n x)) rfl (j x) (g x)) r u b k l)
    (reach : ∀ x, ParentCircuit.limit H I f (n x) (h x) (i x) (t x) (c x) ≤ L x)
    (tiny : ∀ x, L x ≤ 2^(n x))
    (input : Fits r u) (R : Num r u r) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (O : Computes r u (fun x => [sign x]))
    (K : Num r u k) (left : Num r u j) (right : Num r u g) (budgetCode : Num r u B)
    (counted : Num r u (fun x => count I f (n x) (a x))) (time : Num r u l)
    (repair : Num r u (fun x => duration ((parameters I f (n x) (h x) (sign x) (a x)
      (PublicTheorem.protocol I.wire f) H).precision (b x))))

include root reach tiny input R N J T U O K left right budgetCode counted time repair

theorem compile
    (ready : Ready hf C W H h i a L B q k)
    (code : ∀ x, Opened I f (n x) → Bits (q x))
    (Q : Num r u q)
    (stop : Computes r u (fun x => List.ofFn (code x none)))
    (report : SourceCircuit.Reports (r := r) (u := u) (h := h) (i := i) H
      (fun x y => List.ofFn (code x y))) :
    ∃ D : ∀ x, Device (width H (n x)) (q x), Built r u D ∧ ∀ x,
      ∃ J, Factors (bank (G₀ x)) J (RecorderControllerNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  have clock := SourceCircuit.plan_clock (h := h) (sign := sign) (i := i)
    (b := b) C W H input N J counted time repair
  have serves := SourceCircuit.plan_serves (t := t) (c := c) (i := i)
    hf C W H root ready.countFit ready.fit ready.bound ready.draw ready.large ready.parent
    (fun x y => List.ofFn (code x y)) input N J T U O K left right budgetCode counted time repair
    stop report
  let planned := SourceCircuit.plan (t := t) (c := c) (i := i) hf C W H root
    ready.countFit ready.fit ready.bound ready.draw ready.large ready.parent
  exact tag (h := h) (i := i) (t := t) (c := c) (sign := sign) (a := a) (b := b)
    H planned code input R N left right K clock Q ready.bits serves
    (SourceCircuit.plan_exact (t := t) (c := c) (i := i) hf C W H root
      ready.countFit ready.fit ready.bound ready.draw ready.large ready.parent reach tiny ready.cheap)

theorem build
    (ready : Ready hf C W H h i a L B q k)
    (code : ∀ x, Opened I f (n x) → Bits (q x))
    (Q : Num r u q)
    (stop : Computes r u (fun x => List.ofFn (code x none)))
    (report : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
      (w : ∀ y, Opened I f (n (p y))), Access r u s v p → View I f s v (n ∘ p) w →
      Computes s v (fun y => List.ofFn (code (p y) (w y)))) :
    ∃ D : ∀ x, Device (width H (n x)) (q x), Built r u D ∧ ∀ x,
      ∃ J, Factors (bank (G₀ x)) J (RecorderControllerNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  refine compile hf C W H root reach tiny input R N J T U O K left right budgetCode counted time
    repair ready code Q stop ?_
  intro Y s v p x D result A T' U' Z
  apply report p _ A
  exact ResponseSamplerOutcome.view (i := fun y => i (p y)) (z := result) hf C W H x D
    (fun y => OwfCommit.PublicModel.positive I f (h (p y))) (fun y => h (p y))
    A.fit (A.get N) (A.get J) T' U' Z

end
end OwfCommit.ParentCircuitDevice
