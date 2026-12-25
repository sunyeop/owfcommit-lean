import V19FreshProofBudget
import V19ParentProofSchedule
import V19SourceDeviceProofLimit
import V19FreshProofScheduled

/-! A common polynomial measurement bound for the parent, stopping,
freshness, and classical reporting stages. -/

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

open V19RoutineProofGrowth

structure Ready (h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)
    (i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x)))
    (a L B q k : X → ℕ) : Prop where
  countFit : ∀ x, Nat.clog 2 (count I f (n x) (a x)) ≤ k x
  fit : ∀ x, width H (n x) ≤ k x
  bound : ∀ x, H.gates.fuel (n x) ≤ k x
  draw : ∀ x, V19FreshProofDraw.Fits I f (n x) (i x) (h x) (k x)
  large : ∀ x, V19SourceDeviceProof.limit hf C W H (n x) (i x).val (B x) ≤ k x
  parent : ∀ x, room H I f (n x) (h x) (i x) ≤ k x
  cheap : ∀ x, V19FreshProofBound.cap I f H (n x) (L x) ≤ B x
  bits : ∀ x, q x ≤ k x

theorem budget (input : Fits r u) (R : Num r u r) (N : Num r u n)
    (J : Num r u (fun x => (i x).val)) (short : Poly r L)
    (counted : Num r u (fun x => count I f (n x) (a x))) (Q : Num r u q) :
    ∃ B m : X → ℕ, Num r u B ∧ Num r u m ∧
      ∀ k : X → ℕ, (∀ x, m x ≤ k x) → Ready hf C W H h i a L B q k := by
  obtain ⟨B,code,cheap⟩ := V19FreshProofBudget.places (f := f) C W H input R N short
  have large := V19SourceDeviceProof.limit_code hf C W H input N J code
  have parent := (V19ParentProof.sizes C W H (f := f) (normal := h) (i := i) input N J).1
  have need := plus input (plus input (V19RoutineProofSum.logTwo input counted) Q)
    (plus input large parent)
  obtain ⟨m,M,above,fit,bound,_,draw⟩ :=
    V19FreshProofBudget.budget (f := f) (i := i) (h := h) C W H input N need
  refine ⟨B,m,code,M,?_⟩
  intro k ge
  have ok := fun x => (above x).trans (ge x)
  refine ⟨fun x => ?_,fun x => (fit x).trans (ge x),fun x => (bound x).trans (ge x),
    fun x => ?_,fun x => ?_,fun x => ?_,cheap,fun x => ?_⟩
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (ok x))
  · obtain ⟨key,second,later⟩ := draw x
    exact ⟨key.trans (ge x),second.trans (ge x),later.trans (ge x)⟩
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (ok x))
  · exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (ok x))
  · exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (ok x))

end
end OwfCommit.V19ParentProofDevice
