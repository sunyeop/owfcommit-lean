import V19FreshProofDevice
import V19FreshProofPublic
import V19FreshProofBound
import V19PhysicalSender
import V19EndProofDilation
import V19FiniteProofGuard

/-! Coherent physical implementation of the selected root trial.
The saved result consists of the presence bit and all public word bits. -/
namespace OwfCommit.V19FreshProofPhysical

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub
open V19ResponderProofData (Serves Access)
open V19ResponderProofOption (encode)
open V19GaugeProof (Run)
open V19FreshProofTrial (trial length tail)
open V19FreshProofContinuation (after_serves terminal_serves)
open V19GuessProofPrefix (Place step span)
open V19UniformSender (memory width interpreter)
open V19PublicKey (Index)
open V19KeyInjection (Tape)
open V19TrialDilation (destination)
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local irreducible] V19Grid.schedule
variable {X : Type} {r k n l : X → ℕ} {u : X → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : V19UniformSender.Program)


  {t : X → Transcript} {m c : X → Message}
  (sign : X → Bool) (a : X → ℕ)

open V19FreshProofGuard (gated)
open V19FreshProofInstalled (eligible)
open V19FreshProofDevice (Captured)
open V19AdaptiveProofTrialData (Device Built)
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19GaugeProof.Emit (cellCode)
open V19MotionProof (Exact)
open private OwfCommit.V19PublicModel.positive from V19PublicModel

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "C₀" => interpreter.circuit P₀ A
local notation "U₀" => V19EndProofDilation.implementation P₀ A

abbrev setup (A : V19UniformSender.Program) (n : ℕ)
    (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ) :=
  V19PhysicalSender.parameters I f n h sign a
    (interpreter.circuit P₀ A n) (V19EndProofDilation.implementation P₀ A n)

abbrev active (x : X) :=
  eligible (setup (I := I) (f := f) A (n x) (h x) (sign x) (a x)) (i x) (t x) (m x) (c x)

abbrev target (x : X) :=
  V19HeavyCommonWorkspace.atPrefix
    (V19CommonPhysicalRoot.nativeFamily I f (C₀ (n x)) (n x) (h x) (U₀ (n x)) (sign x)
      (OwfCommit.V19PublicModel.positive I f (h x)))
    (V19CommonPhysicalRoot.select I f (C₀ (n x)) (n x) (i x) (t x) (m x) (c x))

include hf C W in
theorem check (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (T : History r u t)
    (M : Computes r u m) (U : Computes r u c) :
    Computes r u (fun x => [decide (active (i := i) (h := h) (t := t) (m := m)
      (c := c) A sign a x)]) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have j : Computes r u (digits fun x => V19PreKeyExecution.boundary S₀ (n x) (i x)) :=
    plus input (times input J cal.span) cal.first
  have own : Fits n (digits n) := V19RoutineProofJoin.fit.mpr (V19RoutineProofGrowth.self _)
  have facts := V19HonestProofPrograms.build f C W own (identity _ _)
  have copies := size own facts.count
  have idx : Poly n (fun x => (i x).val) := copies.mono (fun x => (i x).isLt.le)
  have budget : Poly n (fun x => V19PreKeyExecution.boundary S₀ (n x) (i x)) :=
    (idx.mul (size own facts.span)).add (size own facts.first)
  have test := V19FiniteProofGuard.mask_test hf C W P₀ A input N j budget T M U
  refine V19RoutineProofPredicate.transfer (Q := fun x => active (i := i) (h := h)
    (t := t) (m := m) (c := c) A sign a x) test ?_
  intro x
  change _ ↔ (V19CommonPhysicalRoot.select I f (C₀ (n x)) (n x)
    (i x) (t x) (m x) (c x)).isSome = true
  simp only [V19CommonPhysicalRoot.select]
  split <;> rename_i hx <;> simp [hx]

end
end OwfCommit.V19FreshProofPhysical
