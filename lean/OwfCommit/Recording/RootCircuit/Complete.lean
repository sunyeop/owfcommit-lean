import OwfCommit.Recording.RootCircuit.Physical

/-! Assembly of an adaptive root trial into one coherent device. The
clock for the terminal program only has to cover reachable final rows. -/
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


local notation "positive₀" => OwfCommit.PublicModel.positive I f

open WordAlgorithmBit

private theorem report {w : ℕ} (y : Option (Bits w)) :
    List.ofFn (cellCode w y) = MeasuredProgramSpec.record y := by
  cases y with
  | none =>
    rw [List.ofFn_succ]
    rfl
  | some y =>
    rw [List.ofFn_succ]
    simp [cellCode,RecorderControllerCodec.cell,MeasuredProgramSpec.record]

include hf C W a in
theorem capture {L : X → ℕ}
    (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
    (fit : ∀ x, RootCircuitDraw.Fits I f (n x) (i x) (h x) (k x))
    (bits : ∀ x, F.width (n x) + 1 ≤ k x)
    (last : ∀ x, Tape S₀ (n x) → Transcript → Message →
      Run (Option (Bits (F.width (n x)))) (memory A (n x)) (k x) (l x))
    (input : Fits r u) (H : Computes r u (digits r))
    (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => (i x).val)) (E : Computes r u (digits l))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (ht : ∀ x, (record (t x)).length ≤ L x)
    (hm : ∀ x, (m x).length ≤ L x) (hc : ∀ x, (c x).length ≤ L x)
    (ok : ∀ x z v (y : Message), (record v).length + y.length ≤ RootCircuitBound.cap I f A (n x) (L x) →
      Exact (Function.Embedding.refl _) (last x z v y).plan (l x)
        (TrialDilation.nativeTerminal I f (C₀ (n x)) R₀ (n x) (i x)
          (U₀ (n x)) (sign x) (positive₀ (h x)) z v y))
    (finish : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (q : Y → X)
      (b : ∀ y, Tape S₀ (n (q y))) (t' : Y → Transcript) (c' : Y → Message),
      Access r u s v q → Computes s v (fun y => List.ofFn (b y)) →
        History s v t' → Computes s v c' →
        Serves s v (fun y => (last (q y) (b y) (t' y) (c' y)).plan)
          (fun y => l (q y)) (fun _ => MeasuredProgramSpec.record)) :
    ∃ D : ∀ x, Device (width A (n x)) (F.width (n x)+1),
      Built r u D ∧ ∀ x, Captured (D x)
        (target (i := i) (h := h) (t := t) (m := m) (c := c) A sign x) := by
  let g := active (i := i) (h := h) (t := t) (m := m) (c := c) A sign a
  let P x := trial I f R₀ A (n x) (i x) (h x) (bound x) (fit x)
    none (last x) (t x) (m x) (c x)
  let Q x := gated (g x) none (P x)
  let ticks x := length I f R₀ (n x) (i x) (l x)
  have lengthCode : Computes r u (digits ticks) := by
    have cal := HonestImplementationPrograms.build f C W input N
    have one := number input 1
    have start := plus input (plus input (times input J cal.span) cal.first) one
    have rest := minus input cal.total (plus input start one)
    exact plus input one (plus input one (plus input one (plus input one (plus input rest E))))
  have w := (IndexedHashCircuitEval.widths C input N).2.1
  have stop : Computes r u (fun x => @MeasuredProgramSpec.record (F.width (n x)) none) := by
    apply (uniformBits input (plus input w (number input 1)) false).output
    intro x
    rw [List.replicate_succ]
    simp [MeasuredProgramSpec.record]
  have plan : Serves r u (fun x => (P x).plan) ticks (fun _ => MeasuredProgramSpec.record) :=
    RootCircuitPublic.serves hf C W A bound fit (fun _ => none) last
      input N K J T M U stop finish
  have chosen : Serves r u (fun x => (Q x).plan) ticks (fun _ => MeasuredProgramSpec.record) :=
    RootCircuitGuard.serves g (fun _ => none) P
      (check (h := h) (i := i) hf C W A sign a input N J T M U) stop plan
  have agree : Serves r u (fun x => (Q x).plan) ticks
      (fun x y => List.ofFn (cellCode (F.width (n x)) y)) := by
    simp only [report]
    exact chosen
  refine RootCircuitDevice.capture Q _ input H (SenderCircuitUniform.sizes A input N).1 K
    lengthCode w bits agree ?_
  intro x
  have hP := RootCircuitBound.root I f A (n x) (i x) (h x) (bound x) (fit x)
    (L x) (t x) (m x) (c x) (ht x) (hm x) (hc x)
    (U₀ (n x)) (sign x) (positive₀ (h x)) (last x) (ok x)
  exact RootCircuitInstalled.installed (setup (I := I) (f := f) A (n x) (h x) (sign x) (a x))
    (i x) (t x) (m x) (c x) (Function.Embedding.refl _) (P x) hP

end
end OwfCommit.RootCircuitPhysical
