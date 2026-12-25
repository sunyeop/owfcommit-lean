import V19FlowProofExtendCode
import V19FreshProofBudget

/-! The post-mask continuation acts on the same data subspace as the
parent and the intervening root estimator. The added registers are idle. -/
namespace OwfCommit.V19SourceDeviceProof
open ClassicalInteraction Matrix V19MotionProof V19GaugeProof
open NativeSenderOpening V19PublicKey
open V19UniformSender (memory interpreter width)
open V19HeavyFreshTrial (Opened)
open V19RoutineProofTrace (record)
open V19SlotProofValid (size start)
open V19FreshProofTrial (trial length)
open V19KeyInjection (Tape)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19RoutineProofHistory (History)
open V19ResponderProofData (Serves Access)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19MotionProof.ipull
  V19HeavyFreshTrial.fresh

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "R₀" => V19Abort.rule I.wire f

section Fresh
variable (H : V19UniformSender.Program) {n k : ℕ}
    (h : (V19Grid.schedule I.wire f).normal n = true) (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (bound : H.gates.fuel n ≤ k) (fit : V19FreshProofDraw.Fits I f n i h k)
    (j g : ℕ)
    (last : Tape (V19Grid.schedule I.wire f) n → Transcript → Message → Run (Opened I f n) (memory H n) k 8)
    (t : Transcript) (m c : Message)

local notation "C₀" => interpreter.circuit P₀ H n
local notation "e₀" => start (p := width H n) rfl j g
local notation "D₀" => size (width H n) j g
local notation "Q₀" => trial I f R₀ H n i h bound fit none last t m c

def appended : Run (Opened I f n) D₀ k (length I f R₀ n i 8) :=
  ⟨V19FlowProofExtend.extend j g (Q₀).plan,V19FlowProofExtend.bounded j g _ (Q₀).bound⟩

theorem appended_exact (L : ℕ) (short : (record t).length + m.length + c.length ≤ L)
    (impl : V19InstrumentReflection.Implementation C₀) (sign : Bool) (positive : 1 ≤ n)
    (ok : ∀ a t (c : Message), (record t).length + c.length ≤ V19FreshProofBound.cap I f H n L →
      Exact (Function.Embedding.refl _) (last a t c).plan 8
        (V19HeavyFreshTrial.terminal I f C₀ R₀ n i h impl sign positive (0 : Fin (memory H n)) a t c)) :
    Exact e₀ (appended H h i bound fit j g last t m c).plan (length I f R₀ n i 8)
      (V19HeavyFreshTrial.fresh I f C₀ R₀ n i h impl sign positive (0 : Fin (memory H n)) t m c) := by
  intro E
  have q := V19FreshProofBound.source I f H n i h bound fit L t m c
    (by omega) (by omega) (by omega) impl sign positive (0 : Fin (memory H n)) last ok
  exact (V19FlowProofExtend.eval_extend j g (Q₀).plan (length I f R₀ n i 8) E).trans
    (q (fun v => (E v).submatrix e₀ e₀))

end Fresh

variable {X : Type} {r n k j g : X → ℕ} {u m c : X → Word} {t : X → Transcript}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : V19UniformSender.Program)
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}

include C W in
theorem fresh_clock (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => length I f R₀ (n x) (i x) 8) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have one := number input 1
  have start := plus input (plus input (times input J cal.span) cal.first) one
  have rest := minus input cal.total (plus input start one)
  exact plus input one (plus input one (plus input one (plus input one (plus input rest (number input 8)))))

include hf C W in
theorem appended_serves
    (bound : ∀ x, H.gates.fuel (n x) ≤ k x)
    (fit : ∀ x, V19FreshProofDraw.Fits I f (n x) (i x) (normal x) (k x))
    (last : ∀ x, Tape (V19Grid.schedule I.wire f) (n x) → Transcript → Message →
      Run (Opened I f (n x)) (memory H (n x)) (k x) 8)
    (E : ∀ x, Opened I f (n x) → Word)
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (l : Computes r u (digits j)) (a : Computes r u (digits g))
    (stop : Computes r u (fun x => E x none))
    (finish : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (b : ∀ y, Tape (V19Grid.schedule I.wire f) (n (a y))) (t' : Y → Transcript) (c' : Y → Message),
      Access r u s v a → Computes s v (fun y => List.ofFn (b y)) →
        History s v t' → Computes s v c' →
        Serves s v (fun y => (last (a y) (b y) (t' y) (c' y)).plan)
          (fun _ => 8) (fun y => E (a y))) :
    Serves r u (fun x => (appended H (normal x) (i x) (bound x) (fit x)
      (j x) (g x) (last x) (t x) (m x) (c x)).plan)
      (fun x => length I f R₀ (n x) (i x) 8) E :=
  V19FlowProofExtend.serves (V19SendProofUniform.sizes H input N).1 l a
    (V19FreshProofPublic.serves (enc := E) (l := fun _ => 8) hf C W H bound fit (fun _ => none)
      last input N K J T M U stop finish)

end
end OwfCommit.V19SourceDeviceProof
