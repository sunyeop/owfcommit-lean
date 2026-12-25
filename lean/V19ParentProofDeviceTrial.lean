import V19ParentProofDeviceBudget
import V19SourceDeviceProofBind
import V19AdaptiveProofTrialStart
import V19EndLiftProofSource
import V19RecordProofRoutines
import V19RecordProofConcrete

/-! Tag the fine outcome register of an exact source plan without
changing the pullback on any retained-bank observable. -/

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
open V19GaugeProof (Run)
open V19GaugeProof.Bank (Factors)
open V19AdaptiveProofTrialData (Device Built Tagged)
open V19ResponderProofData (Serves)
open V19MotionProof (Exact)

attribute [local irreducible] V19MotionProof.ipull V19HeavyFreshTrial.fresh
  V19CommonPhysicalRoot.masks V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  V19EndLiftProofSource.root V19EndLiftProofSource.trial

local notation "P₀" => V19PublicTheorem.protocol I.wire f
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
      ∃ J, Factors (bank (G₀ x)) J (V19RecordProofNative.trial (G₀ x) (b x) (i x) (t x) (c x)) ∧
        Tagged (D x) rfl J (code x) := by
  obtain ⟨D,built,tagged⟩ := V19AdaptiveProofTrialStart.compile (p := fun x => width H (n x))
    (j := j) (g := g) (fun x => (P x).plan) code input R
    (V19SendProofUniform.sizes H input N).1 left right K time Q bits
    (fun x => (P x).bound) serves
  refine ⟨D,built,?_⟩
  intro x
  exact ⟨_,V19SourceDeviceProof.refine_trial (e₀ x)
    (V19EndLiftProofSource.installed (G₀ x) (b x) (i x) (t x) (c x)) (ok x),tagged x rfl _ (ok x)⟩

end
end OwfCommit.V19ParentProofDevice
