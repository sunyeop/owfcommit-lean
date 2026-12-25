import V19RecordProofRootKit
import V19RecordProofRootBoard
import V19RecordProofConcrete
import V19TargetProofInputs

/-! Generate coherent verdict devices after binding the requested estimate. -/
namespace OwfCommit.V19RecordProofPhysical

open ClassicalInteraction Matrix V19GaugeProof
open V19RecordProofRequest (Query Prefix Packed Fresh RootInput cost fuel)
open V19RecordProofProgram (Devices Generates Allocation)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse cell_decoder)
open V19FreshProofSlot (good)
open V19AdaptiveProofTrial (Tagged Built Device)
open V19GuessProofCompile (Emits)
open V19HeavySourceEstimate (estimator)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofRelease
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open V19RecordProofRootKit (Clock Enquiry Board Verifies)
open V19RecordProofConcrete (parameters)
open V19PublicKey (Index)
open V19FairTapeMachine (WidthCode)
open V19IndexedWireHash (Code)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter width)
open V19CommonPhysicalRoot (select)
open V19PublicTheorem (protocol)
open V19RoutineProofTrace (record)
open V19RecordProofGuard (trace restore compute)
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) (h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    (L : X → ℕ)

abbrev bits (d : ℕ → ℕ) (q : ℕ+) (a : Request interpreter) (n : X → ℕ) (x : X) :=
  V19MeasuredCHVFamily.width d a.extractionExponent (fun _ => q) (n x)
abbrev precision (x : X) := V19FiniteGateCompiler.precision I f (n x)
  a.bindingExponent (bits d q a n x)
abbrev counts (x : X) := (V19Grid.schedule I.wire f).copies.count (n x)
abbrev sender (x : X) := parameters I f (n x) (h x) a.orientation a.bindingExponent
  (protocol I.wire f) a.sender
abbrev RequestAt := Query L (counts I f n)
abbrev ResponseAt := Enquiry L (counts I f n) (precision I f q a n)
abbrev DevicesAt := Board L (counts I f n) (precision I f q a n)
  (fun x => width a.sender (n x)) (fun x => F.width (n x))

local notation "m" => precision I f q a n
local notation "b" => bits d q a n
local notation "c" => counts I f n
local notation "S" => sender I f a n h
local notation "Y" => RequestAt I f n L
local notation "Z" => ResponseAt I f q a n L
local notation "D" => DevicesAt I f q a n L

def packet (x : X) (t : Transcript) (w u : Message) (i : Fin (c x)) : Y :=
  ⟨x,trace (L x) t,V19RecordProofGuard.message (L x) w,V19RecordProofGuard.message (L x) u,i⟩

abbrev mode (y : Y) :=
  select I f (S y.x).circuit (n y.x) y.i y.t.val y.w.val y.h.val

structure Correct (B : D) : Prop where
  guess : ∀ y : Y, (mode I f a n h L y).isSome = true →
    Same (estimator (B.guess y).dilation (V19UniformEstimateCutoff.pairs (m y.x)))
      ((S y.x).estimate (b y.x) (mode I f a n h L y) ())
  trial : ∀ z : Z, ∃ J,
    Same J ((S z.q.x).trial (mode I f a n h L z.q)) ∧
      Tagged (B.trial z) rfl J (cellCode (F.width (n z.q.x)))
  verdict : Verifies B

variable {r j g k : X → ℕ} {u : X → Word}
  {B : DevicesAt I f q a n L}
  {v : RequestAt I f n L → Word} {w : ResponseAt I f q a n L → Word}

theorem packed (cap : Num r u L)
    {T : Type} {s : T → ℕ} {z : T → Word} (p : T → X)
    (t : T → Transcript) (mask ctrl : T → Message) (i : ∀ y, Fin (c (p y)))
    (A : Access r u s z p) (T₀ : V19RoutineProofHistory.History s z t)
    (M : Computes s z mask) (U : Computes s z ctrl) (I' : Num s z (fun y => (i y).val)) :
    Prefix r u s z (fun y => packet I f n L (p y) (t y) (mask y) (ctrl y) (i y)) where
  base := A
  history := compute (fun _ => record) (fun _ => []) (fun _ => by decide)
    t A.fit (A.get cap) (V19RoutineProofHistory.empty A.fit) T₀
  mask := compute (fun _ => (id : Word → Word)) (fun _ => []) (fun _ => by decide)
    mask A.fit (A.get cap) (literal A.fit []) M
  ctrl := compute (fun _ => (id : Word → Word)) (fun _ => []) (fun _ => by decide)
    ctrl A.fit (A.get cap) (literal A.fit []) U
  site := I'

local notation "dil" => (fun x => V19SlotProofValid.start
  (p := width a.sender (n x)) rfl (j x) (g x))
local notation "times" => (fun x => 12*(V19UniformEstimateCutoff.pairs (m x)+1)+7)

def service (P : Packed r u v) (T : RootInput r u w)
    (A : Generates B r u v w) (valid : Correct I f q a n h L B)
    (cap : Num r u L) (M : Num r u m) (N : Num r u (fun x => F.width (n x)))
    (U : Num r u (fun x => V19UniformEstimateCutoff.pairs (m x)))
    (J : Num r u j) (G : Num r u g) (K : Num r u k) (fit : Allocation B j g k) :
    V19RecordProofRoot.Family S (fun _ => id) L dil r u b k times where
  estimate x t z l i :=
    (fit.space (packet I f n L x t z l i)).run (V19UniformEstimateCutoff.pairs (m x))
  repair x t z l i y :=
    V19RecordProofRootKit.repair fit ⟨packet I f n L x t z l i,y⟩
  correct x t z l i lim yes := by
    change (record t).length + z.length + l.length ≤ L x at lim
    let q₀ : Y := ⟨x,⟨t,by omega⟩,⟨z,by change z.length ≤ _; omega⟩,
      ⟨l,by change l.length ≤ _; omega⟩,i⟩
    have ht : trace (L x) t = q₀.t := Subtype.ext (restore q₀.t.property)
    have hz : V19RecordProofGuard.message (L x) z = q₀.w := Subtype.ext (restore q₀.w.property)
    have hl : V19RecordProofGuard.message (L x) l = q₀.h := Subtype.ext (restore q₀.h.property)
    unfold packet
    rw [ht,hz,hl]
    intro E
    exact ((fit.space q₀).correct _ E).trans (valid.guess q₀ yes _)
  match_repair x t z l i lim yes := by
    change (record t).length + z.length + l.length ≤ L x at lim
    let q₀ : Y := ⟨x,⟨t,by omega⟩,⟨z,by change z.length ≤ _; omega⟩,
      ⟨l,by change l.length ≤ _; omega⟩,i⟩
    have ht : trace (L x) t = q₀.t := Subtype.ext (restore q₀.t.property)
    have hz : V19RecordProofGuard.message (L x) z = q₀.w := Subtype.ext (restore q₀.w.property)
    have hl : V19RecordProofGuard.message (L x) l = q₀.h := Subtype.ext (restore q₀.h.property)
    unfold packet
    rw [ht,hz,hl]
    intro y
    exact V19RecordProofRootKit.verified valid.verdict fit ⟨q₀,y⟩ _ _
      (valid.trial ⟨q₀,y⟩) (valid.guess q₀ yes)
  serves p t z l i acc V C H I' :=
    (V19RecordProofProgram.serves A fit J G K U).pull
      (P.access _ (packed I f n L cap p t z l i acc V C H I'))
  repairs p t z l i y acc V C H I' Y' :=
    (V19RecordProofRootKit.serves fit A J G K M N).pull
      (T.access (fun j => ⟨packet I f n L (p j) (t j) (z j) (l j) (i j),y j⟩)
        (packed I f n L cap p t z l i acc V C H I') Y')

end
end OwfCommit.V19RecordProofPhysical
