import V19SourceDeviceProofPlan
import V19SourceDeviceProofServe

/-! The uniform source schedule uses the same classical endpoint encoder
before and after the root-estimator workspace is attached. -/
namespace OwfCommit.V19SourceDeviceProof
open ClassicalInteraction V19PublicKey V19IndexedWireHash
open V19UniformSender (width memory interpreter)
open V19FairTapeMachine (WidthCode)
open V19RoutineProofTrace (record)
open V19StackProofCode (Word)
open V19RecordProofConcrete (parameters)
open V19FreshProofScheduled (count)
open V19EndLiftProofSource (source bank)
open V19SlotProofValid (start)
open V19MotionProof (Exact)
open V19HeavyFreshTrial (Opened)
open V19GaugeProof (Run duration)
open V19KeyInjection (Tape)
open V19ParentProof (room ticks)
open V19EndProofDilation (implementation)
open private OwfCommit.V19PublicModel.positive from V19PublicModel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19MotionProof.ipull V19HeavyFreshTrial.fresh
  V19CommonPhysicalRoot.masks V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  V19EndLiftProofSource.root V19EndLiftProofSource.trial V19ParentProofRoot.stop
  V19ParentProofLift.guarded appended

variable {X : Type} {r n a b j g L B k l : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : V19UniformSender.Program)
    {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {sign : X → Bool}

local notation "A₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f
local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "G₀" => (fun x => parameters I f (n x) (h x) (sign x) (a x) P₀ H)
local notation "e₀" => (fun x => start (p := width H (n x)) rfl (j x) (g x))
local notation "V₀" => (fun x => OwfCommit.V19PublicModel.positive I f (h x))
local notation "D₀" => (fun x => width H (n x) + j x + 2 + (g x+2))
local notation "length₀" => (fun x => V19FreshProofTrial.length I f R₀ (n x) (i x) 8)
local notation "duration₀" => (fun x => V19ParentProofRoot.clock I f (n x) (a x) (l x)
    ((G₀ x).precision (b x)))
local notation "reach₀" => (fun x => V19ParentProof.limit H I f (n x) (h x) (i x) (t x) (c x))

variable (root : V19RecordProofRoot.Family
      (D := fun x => width H (n x) + j x + 2 + (g x+2))
      (fun x => parameters I f (n x) (h x) (sign x) (a x)
        (V19PublicTheorem.protocol I.wire f) H)
      (fun _ => id) L (fun x => start (p := width H (n x)) rfl (j x) (g x)) r u b k l)
    (countFit : ∀ x, Nat.clog 2 (count I f (n x) (a x)) ≤ k x)
    (fit : ∀ x, width H (n x) ≤ k x)
    (bound : ∀ x, H.gates.fuel (n x) ≤ k x)
    (draw : ∀ x, V19FreshProofDraw.Fits I f (n x) (i x) (h x) (k x))
    (large : ∀ x, limit hf C W H (n x) (i x).val (B x) ≤ k x)
    (parent : ∀ x, room H I f (n x) (h x) (i x) ≤ k x)
    (reach : ∀ x, V19ParentProof.limit H I f (n x) (h x) (i x) (t x) (c x) ≤ L x) (tiny : ∀ x, L x ≤ 2^(n x))
    (cheap : ∀ x, V19FreshProofBound.cap I f H (n x) (L x) ≤ B x)

local notation "S₀" => (fun x => V19ParentProofRoot.stop root countFit x (i x))
local notation "last₀" => (fun x z p v =>
    sourceLast hf C W H ⟨n x,i x,z,p,v,sign x⟩ (B x) (fit x) (large x) (h x) (V₀ x) 0)
local notation "Q₀" => (fun x => appended H (h x) (i x) (bound x) (draw x)
    (j x) (g x) (last₀ x))
local notation "clock₀" => (fun x => ticks I f (n x) (h x) (i x) + (duration₀ x + length₀ x))

open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofHistory (History)
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19EndProofModel (Position)
open V19FreshProofScheduled (count)
open V19PublicKey
open V19EndProofModel (sender)

variable (E : ∀ x, Opened I f (n x) → Word)

def Reports : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X)
    (x : ∀ y, Position I f H (n (p y)))
    (D : ∀ y, Second I f H (n (p y)) (i (p y)) (x y))
    (result : ∀ y, Option (Bits (width H (n (p y))+1))),
    Access r u s v p → History s v (fun y => (x y).transcript) →
    Computes s v (fun y => (x y).control) →
    Computes s v (fun y => V19FlowProofSpec.record (result y)) →
    Computes s v (fun y => E (p y) (outcome H (x y) (D y) (h (p y)) (V₀ (p y)) (result y)))

variable (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (O : Computes r u (fun x => [sign x]))
    (K : Num r u k) (left : Num r u j) (right : Num r u g) (budget : Num r u B)
    (counted : Num r u (fun x => count I f (n x) (a x))) (time : Num r u l)
    (repair : Num r u (fun x => duration ((parameters I f (n x) (h x) (sign x) (a x)
      (V19PublicTheorem.protocol I.wire f) H).precision (b x))))

include input counted time repair in
theorem stopped_clock : Num r u duration₀ :=
  plus input (number input 1)
    (plus input (times input counted (plus input time repair)) time)

include input C W N J counted time repair in
theorem plan_clock : Num r u clock₀ := by
  have tick := (V19ParentProof.sizes C W H (f := f) (normal := h) (i := i) input N J).2
  exact plus input tick (plus input
    (stopped_clock (h := h) (sign := sign) (b := b) H input counted time repair)
    (fresh_clock (i := i) (f := f) C W input N J))

include input N J T U O K left right budget counted time repair in
theorem plan_serves (stop : Computes r u (fun x => E x none))
    (report : Reports (r := r) (u := u) (h := h) (i := i) H E) :
    Serves r u (fun x =>
      (plan (t := t) (c := c) (i := i) hf C W H root countFit fit bound draw large parent x).plan)
      clock₀ E := by
  have P := (V19SendProofUniform.sizes H input N).1
  have D : Num r u D₀ := plus input
    (plus input (plus input P left) (number input 2)) (plus input right (number input 2))
  have bits := (V19HashProofEval.widths C input N).2.1
  have dur := stopped_clock (h := h) (sign := sign) (b := b) H input counted time repair
  refine V19ParentProofLift.guarded_serves hf C W H (normal := h) (i := i) S₀ Q₀ E
    input N J T U K parent left right dur stop ?_
  intro Y s y p w m v G _ X₁ X₂ X₃
  refine ⟨V19ParentProofRoot.serves root countFit p w m v (fun a => i (p a))
    G X₁ X₂ X₃ (G.get J) D K bits counted time repair,?_⟩
  apply appended_serves hf C W H (normal := fun a => h (p a)) (i := fun a => i (p a))
    (fun a => bound (p a)) (fun a => draw (p a)) (fun a => last₀ (p a)) (fun a => E (p a))
    G.fit (G.get N) (G.get K) (G.get J) X₁ X₂ X₃ (G.get left) (G.get right) (G.get stop)
  intro Z d' z q coins t' c' H' _ T' U'
  let F₀ := G.trans H'
  let a := fun y => p (q y)
  let req := fun y => (⟨n (a y),i (a y),coins y,t' y,c' y,sign (a y)⟩ : Request I f)
  apply source_serves hf C W H (q := req) (L := fun y => B (a y))
    (fun y => fit (a y)) (fun y => large (a y)) (fun y => V₀ (a y)) F₀.fit
    (F₀.get N) (F₀.get J) T' U' (F₀.get O) (F₀.get K) (F₀.get budget)
    (fun y => h (a y)) (fun y => E (a y)) (F₀.get stop)
  intro Y' s' y' p' D' res F' X₀
  exact report _ (fun i' => pos H (req (p' i'))) D' res
    (F₀.trans F') (F'.get T') (F'.get U') X₀

end
end OwfCommit.V19SourceDeviceProof
