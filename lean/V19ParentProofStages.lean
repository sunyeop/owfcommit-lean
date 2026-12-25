import V19ParentProofBind
import V19FiniteProofGuard

/-! Uniform composition on the reported parent fields only. A rejected
source control leaves the sender unchanged and emits the abort code. -/
namespace OwfCommit.V19ParentProof

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap project)
open V19RoutineProofSequence (Data serial)
open V19HonestProofLayout (code)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode byCode failed)
open V19TailProofCode (point sent)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19ResponderProofCompose (thenDo transform)
open V19TargetProofSchedule (Num)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open V19RoutineProofPredicate (Checks branch transfer)
open V19RoutineProofGrowth (Poly)
open V19ResponderProofCompose (fixed)

section
variable {X : Type} {r t d k : X → ℕ} {u : X → Word}
    {Z : X → Type} {E : ∀ x, Z x → Word} {A : X → Prop} [DecidablePred A]
    (P Q : ∀ x, V19GaugeProof.Run (Z x) (d x) (k x) (t x))

theorem select_runs (check : Checks r u A)
    (yes : Serves r u (fun x => (P x).plan) t E)
    (no : Serves r u (fun x => (Q x).plan) t E) :
    Serves r u (fun x => (if A x then P x else Q x).plan) t E := by
  constructor
  · intro Y s v a h H L len
    apply branch (P := fun y => A (a y)) H.fit (H.get check)
    · let p := fun i : {y // A (a y)} => i.val
      apply (yes.command _ _ (H.restrict p) (L.restrict p) (fun i => len (p i))).output
      intro i
      simp only [p,ite_eq_left i.property]
    · let p := fun i : {y // ¬ A (a y)} => i.val
      apply (no.command _ _ (H.restrict p) (L.restrict p) (fun i => len (p i))).output
      intro i
      simp only [p,ite_eq_right i.property]
  · intro Y s v a h H L len
    apply branch (P := fun y => A (a y)) H.fit (H.get check)
    · let p := fun i : {y // A (a y)} => i.val
      apply (yes.output _ _ (H.restrict p) (L.restrict p) (fun i => len (p i))).output
      intro i
      simp only [p,ite_eq_left i.property]
    · let p := fun i : {y // ¬ A (a y)} => i.val
      apply (no.output _ _ (H.restrict p) (L.restrict p) (fun i => len (p i))).output
      intro i
      simp only [p,ite_eq_right i.property]
end


open V19GaugeProof (Run)
open V19HeavyFreshTrial (Opened)
open V19UniformSender (memory interpreter)
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n k s b : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {Y : X → Type}
    (S : ∀ x, Transcript → Message → Message → Run (Y x) (memory A (n x)) (k x) (s x))
    (Q : ∀ x, Transcript → Message → Message →
      Run (Opened I f (n x)) (memory A (n x)) (k x) (b x))
    (E : ∀ x, Opened I f (n x) → Word)

local notation "P₀" => V19PublicTheorem.protocol I.wire f
local notation "M₀" => (fun x => interpreter.circuit P₀ A (n x))
local notation "clock₀" => (fun x => ticks I f (n x) (normal x) (i x))
local notation "limit₀" => (fun x => limit A I f (n x) (normal x) (i x) (t x) (c x))

def Stages (r : X → ℕ) (u : X → Word) (L : X → ℕ) : Prop :=
  ∀ {Z : Type} {d : Z → ℕ} {v : Z → Word} (a : Z → X)
    (p : Z → Transcript) (m c : Z → Message), Access r u d v a →
    (∀ z, (record (p z)).length + (m z).length + (c z).length ≤ L (a z)) →
    History d v p → Computes d v m → Computes d v c →
    Serves d v (fun z => (S (a z) (p z) (m z) (c z)).plan) (fun z => s (a z)) (fun _ _ => []) ∧
    Serves d v (fun z => (Q (a z) (p z) (m z) (c z)).plan) (fun z => b (a z)) (fun z => E (a z))

include hf C W


theorem combined_serves (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (K : Num r u k)
    (cap : ∀ x, room A I f (n x) (normal x) (i x) ≤ k x)
    (duration : Num r u s) (abort : Computes r u (fun x => E x none))
    (consumers : Stages A S Q E r u limit₀) :
    Serves r u (fun x => (combined A I f (n x) (normal x) (i x) (t x) (c x) (k x) (cap x)
      (S x) (Q x)).plan) (fun x => clock₀ x + (s x + b x)) E := by
  have B := serves hf C W A (normal := normal) (i := i) input N J T U K cap
  have D := (sizes C W A (f := f) (normal := normal) (i := i) input N J).2
  apply thenDo (m := fun x => s x+b x)
    (fun x p => (V19SourceDeviceProof.next (M₀ x) (S x) (Q x) none p).plan) B K D
  intro Z d v a h H _ _ L
  let p := fun z => (run A I f (n (a z)) (normal (a z)) (i (a z)) (t (a z)) (c (a z))
    (k (a z)) (cap (a z))).plan.output (h z)
  apply V19ResponderProofOption.serves (o := p) (e := fun _ => payload) H.fit L
  · intro Z' d' v' g y G eq R
    obtain ⟨T',M',U'⟩ := fields (v := y) G.fit R
    have L' : ∀ z, (record (y z).1).length + (y z).2.1.length + (y z).2.2.length ≤ limit₀ (a (g z)) :=
      fun z => length_bound A I f _ _ _ _ _ _ (cap (a (g z))) (h (g z)) (eq z)
    obtain ⟨R₁,R₂⟩ := consumers _ _ _ _ (H.trans G) L' T' M' U'
    dsimp only [p] at eq
    simp only [eq,V19SourceDeviceProof.next]
    apply thenDo (m := fun z => b (a (g z)))
      (fun z _ => (Q (a (g z)) (y z).1 (y z).2.1 (y z).2.2).plan)
      R₁ ((H.trans G).get K) ((H.trans G).get duration)
    intro Y' s' u' a' _ G' _ _ _
    exact R₂.pull G'
  · intro Z' d' v' g G eq
    dsimp only [p] at eq
    simp only [eq,V19SourceDeviceProof.next]
    exact fixed (v := fun _ => none) ((H.trans G).get abort)


theorem membership (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) :
    Checks r u (fun x => member A I f (n x) (normal x) (i x) (t x) (c x)) := by
  have D := (clocks C W (f := f) (normal := normal) (i := i) input N J).1
  have H : Fits n (digits n) := fit.mpr (V19RoutineProofGrowth.self _)
  have cal := V19HonestProofPrograms.build f C W H (identity _ _)
  have cut : Poly n (fun x => V19FreshParent.sourceCut I.wire f (n x) (normal x) (i x)) := by
    apply ((size H cal.count).mul (size H cal.span)).mono
    intro x
    exact (V19SourceClock.boundary_lt_end I.wire f (n x) (normal x) (i x)).le.trans
      (Nat.mul_le_mul_right _ (i x).isLt)
  exact transfer (V19FiniteProofGuard.source_test hf C W P₀ A input N D cut T U)
    (fun _ => Iff.rfl)

theorem guarded_serves (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (K : Num r u k)
    (cap : ∀ x, room A I f (n x) (normal x) (i x) ≤ k x)
    (duration : Num r u s) (abort : Computes r u (fun x => E x none))
    (consumers : Stages A S Q E r u limit₀) :
    Serves r u (fun x => (guarded A I f (n x) (normal x) (i x) (t x) (c x) (k x) (cap x)
      (S x) (Q x)).plan) (fun x => clock₀ x + (s x + b x)) E := by
  have H := membership hf C W A (normal := normal) (i := i) input N J T U
  apply select_runs
    (fun x => combined A I f (n x) (normal x) (i x) (t x) (c x) (k x) (cap x) (S x) (Q x))
    (fun _ => V19GaugeProof.idle none) H
  · exact combined_serves hf C W A (normal := normal) (i := i) S Q E input N J T U K cap
      duration abort consumers
  · exact fixed (v := fun _ => none) abort

end
end OwfCommit.V19ParentProof
