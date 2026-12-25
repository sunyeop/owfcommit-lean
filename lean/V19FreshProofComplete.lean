import V19FreshProofPhysical

/-! Assembly of an adaptive root trial into one coherent device. The
clock for the terminal program only has to cover reachable final rows. -/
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


local notation "positive₀" => OwfCommit.V19PublicModel.positive I f

open V19RoutineProofBit

private theorem report {w : ℕ} (y : Option (Bits w)) :
    List.ofFn (cellCode w y) = V19FlowProofSpec.record y := by
  cases y with
  | none =>
    rw [List.ofFn_succ]
    rfl
  | some y =>
    rw [List.ofFn_succ]
    simp [cellCode,V19RecordProofCodec.cell,V19FlowProofSpec.record]

include hf C W a in
theorem capture {L : X → ℕ}
    (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
    (fit : ∀ x, V19FreshProofDraw.Fits I f (n x) (i x) (h x) (k x))
    (bits : ∀ x, F.width (n x) + 1 ≤ k x)
    (last : ∀ x, Tape S₀ (n x) → Transcript → Message →
      Run (Option (Bits (F.width (n x)))) (memory A (n x)) (k x) (l x))
    (input : Fits r u) (H : Computes r u (digits r))
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => (i x).val)) (E : Computes r u (digits l))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (ht : ∀ x, (record (t x)).length ≤ L x)
    (hm : ∀ x, (m x).length ≤ L x) (hc : ∀ x, (c x).length ≤ L x)
    (ok : ∀ x z v (y : Message), (record v).length + y.length ≤ V19FreshProofBound.cap I f A (n x) (L x) →
      Exact (Function.Embedding.refl _) (last x z v y).plan (l x)
        (V19TrialDilation.nativeTerminal I f (C₀ (n x)) R₀ (n x) (i x)
          (U₀ (n x)) (sign x) (positive₀ (h x)) z v y))
    (finish : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (q : Y → X)
      (b : ∀ y, Tape S₀ (n (q y))) (t' : Y → Transcript) (c' : Y → Message),
      Access r u s v q → Computes s v (fun y => List.ofFn (b y)) →
        History s v t' → Computes s v c' →
        Serves s v (fun y => (last (q y) (b y) (t' y) (c' y)).plan)
          (fun y => l (q y)) (fun _ => V19FlowProofSpec.record)) :
    ∃ D : ∀ x, Device (width A (n x)) (F.width (n x)+1),
      Built r u D ∧ ∀ x, Captured (D x)
        (target (i := i) (h := h) (t := t) (m := m) (c := c) A sign x) := by
  let g := active (i := i) (h := h) (t := t) (m := m) (c := c) A sign a
  let P x := trial I f R₀ A (n x) (i x) (h x) (bound x) (fit x)
    none (last x) (t x) (m x) (c x)
  let Q x := gated (g x) none (P x)
  let ticks x := length I f R₀ (n x) (i x) (l x)
  have lengthCode : Computes r u (digits ticks) := by
    have cal := V19HonestProofPrograms.build f C W input N
    have one := number input 1
    have start := plus input (plus input (times input J cal.span) cal.first) one
    have rest := minus input cal.total (plus input start one)
    exact plus input one (plus input one (plus input one (plus input one (plus input rest E))))
  have w := (V19HashProofEval.widths C input N).2.1
  have stop : Computes r u (fun x => @V19FlowProofSpec.record (F.width (n x)) none) := by
    apply (uniformBits input (plus input w (number input 1)) false).output
    intro x
    rw [List.replicate_succ]
    simp [V19FlowProofSpec.record]
  have plan : Serves r u (fun x => (P x).plan) ticks (fun _ => V19FlowProofSpec.record) :=
    V19FreshProofPublic.serves hf C W A bound fit (fun _ => none) last
      input N K J T M U stop finish
  have chosen : Serves r u (fun x => (Q x).plan) ticks (fun _ => V19FlowProofSpec.record) :=
    V19FreshProofGuard.serves g (fun _ => none) P
      (check (h := h) (i := i) hf C W A sign a input N J T M U) stop plan
  have agree : Serves r u (fun x => (Q x).plan) ticks
      (fun x y => List.ofFn (cellCode (F.width (n x)) y)) := by
    simp only [report]
    exact chosen
  refine V19FreshProofDevice.capture Q _ input H (V19SendProofUniform.sizes A input N).1 K
    lengthCode w bits agree ?_
  intro x
  have hP := V19FreshProofBound.root I f A (n x) (i x) (h x) (bound x) (fit x)
    (L x) (t x) (m x) (c x) (ht x) (hm x) (hc x)
    (U₀ (n x)) (sign x) (positive₀ (h x)) (last x) (ok x)
  exact V19FreshProofInstalled.installed (setup (I := I) (f := f) A (n x) (h x) (sign x) (a x))
    (i x) (t x) (m x) (c x) (Function.Embedding.refl _) (P x) hP

end
end OwfCommit.V19FreshProofPhysical
