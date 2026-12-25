import V19ParentProofDeviceTrial
import V19SourceDeviceProofSchedule
import V19ResponderProofOutcome

/-! Compile the guarded source and stopped root into one physical
trial.  Its tagged fine outcomes retain the prescribed reference bank. -/

namespace OwfCommit.V19ParentProofDevice

open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19UniformSender (width)
open V19FairTapeMachine (WidthCode)
open V19StackProofCode (Word)
open V19FreshProofScheduled (count)
open V19ParentProof (room)
open V19TargetProofSchedule (Num)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofHistory (History)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n a b j g L B k l q : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : V19UniformSender.Program)
    {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {sign : X → Bool}

open V19RecordProofConcrete (parameters)
open V19EndLiftProofSource (source bank)
open V19SlotProofValid (start)
open V19HeavyFreshTrial (Opened)
open V19GaugeProof (duration)
open V19GaugeProof.Bank (Factors)
open V19AdaptiveProofTrialData (Device Built Tagged)
open V19ResponderProofData (Access)
open V19ResponderProofView (View)
open private OwfCommit.V19PublicModel.positive from V19PublicModel

attribute [local irreducible] V19MotionProof.ipull V19HeavyFreshTrial.fresh
  V19CommonPhysicalRoot.masks V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  V19EndLiftProofSource.root V19EndLiftProofSource.trial V19ParentProofRoot.stop
  V19ParentProofLift.guarded V19SourceDeviceProof.appended

local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "G₀" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P₀ H)
local notation "e₀" => (fun x => start (p := width H (n x)) rfl (j x) (g x))

variable (root : V19RecordProofRoot.Family
      (D := fun x => width H (n x) + j x + 2 + (g x+2))
      (fun x => parameters I f (n x) (h x) (sign x) (a x)
        (V19PublicTheorem.protocol I.wire f) H)
      (fun _ => id) L (fun x => start (p := width H (n x)) rfl (j x) (g x)) r u b k l)
    (reach : ∀ x, V19ParentProof.limit H I f (n x) (h x) (i x) (t x) (c x) ≤ L x)
    (tiny : ∀ x, L x ≤ 2^(n x))
    (input : Fits r u) (R : Num r u r) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (O : Computes r u (fun x => [sign x]))
    (K : Num r u k) (left : Num r u j) (right : Num r u g) (budgetCode : Num r u B)
    (counted : Num r u (fun x => count I f (n x) (a x))) (time : Num r u l)
    (repair : Num r u (fun x => duration ((parameters I f (n x) (h x) (sign x) (a x)
      (V19PublicTheorem.protocol I.wire f) H).precision (b x))))

include root reach tiny input R N J T U O K left right budgetCode counted time repair

theorem compile
    (ready : Ready hf C W H h i a L B q k)
    (code : ∀ x, Opened I f (n x) → Bits (q x))
    (Q : Num r u q)
    (stop : Computes r u (fun x => List.ofFn (code x none)))
    (report : V19SourceDeviceProof.Reports (r := r) (u := u) (h := h) (i := i) H
      (fun x y => List.ofFn (code x y))) :
    ∃ D : ∀ x, Device (width H (n x)) (q x), Built r u D ∧ ∀ x,
      ∃ J, Factors (bank (G₀ x)) J (V19RecordProofNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  have clock := V19SourceDeviceProof.plan_clock (h := h) (sign := sign) (i := i)
    (b := b) C W H input N J counted time repair
  have serves := V19SourceDeviceProof.plan_serves (t := t) (c := c) (i := i)
    hf C W H root ready.countFit ready.fit ready.bound ready.draw ready.large ready.parent
    (fun x y => List.ofFn (code x y)) input N J T U O K left right budgetCode counted time repair
    stop report
  let planned := V19SourceDeviceProof.plan (t := t) (c := c) (i := i) hf C W H root
    ready.countFit ready.fit ready.bound ready.draw ready.large ready.parent
  exact tag (h := h) (i := i) (t := t) (c := c) (sign := sign) (a := a) (b := b)
    H planned code input R N left right K clock Q ready.bits serves
    (V19SourceDeviceProof.plan_exact (t := t) (c := c) (i := i) hf C W H root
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
      ∃ J, Factors (bank (G₀ x)) J (V19RecordProofNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  refine compile hf C W H root reach tiny input R N J T U O K left right budgetCode counted time
    repair ready code Q stop ?_
  intro Y s v p x D result A T' U' Z
  apply report p _ A
  exact V19ResponderProofOutcome.view (i := fun y => i (p y)) (z := result) hf C W H x D
    (fun y => OwfCommit.V19PublicModel.positive I f (h (p y))) (fun y => h (p y))
    A.fit (A.get N) (A.get J) T' U' Z

end
end OwfCommit.V19ParentProofDevice
