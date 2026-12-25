import V19ParentProofDeviceCore

/-! Specialize the compiled trial to the slot and fingerprint selected by
the recorded source. This works for every input transcript and control. -/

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

open V19ResponderProofLabel (Seed code read)
open V19FiniteGateSet (basis)

theorem label {padded : X → ℕ}
    {z : ∀ x, Fin (padded x)} {seed : ∀ x, Seed (d (n x)) (b x)}
    (ready : Ready hf C W H h i a L B (fun x => V19ResponderProofLabel.width (n x) (b x)) k)
    (bits : Num r u b) (slot : Num r u (fun x => (z x).val))
    (seeds : Computes r u (fun x => List.ofFn ((basis _).symm (seed x)))) :
    ∃ D : ∀ x, Device (width H (n x)) (V19ResponderProofLabel.width (n x) (b x)),
      Built r u D ∧ ∀ x, ∃ J, Factors (bank (G₀ x)) J
        (V19RecordProofNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
          Tagged (D x) rfl J (fun o => code (n x) (b x)
            (read I f (n x) (b x) (z x) (seed x) (some o))) := by
  refine compile hf C W H root reach tiny input R N J T U O K left right budgetCode counted time
    repair ready (fun x o => code (n x) (b x)
      (read I f (n x) (b x) (z x) (seed x) (some o)))
    (V19ResponderProofFingerprint.width input N bits) ?_ ?_
  · apply (V19ResponderProofFingerprint.no input N bits).output
    intro x
    exact congrArg (fun l => List.ofFn (code (n x) (b x) l))
      (V19ResponderProofView.empty_read (I := I) (f := f) (m := n x)
        (v := none) (Or.inl rfl) (z x) (seed x)).symm
  · intro Y s v p x D result A T' U' Z
    exact V19ResponderProofOutcome.uniform (i := fun y => i (p y)) (z := result)
      (j := fun y => z (p y)) (g := fun y => seed (p y)) hf C W H x D
      (fun y => OwfCommit.V19PublicModel.positive I f (h (p y))) (fun y => h (p y))
      A.fit (A.get N) (A.get J) T' U' Z (A.get bits) (A.get slot) (A.get seeds)

end
end OwfCommit.V19ParentProofDevice
