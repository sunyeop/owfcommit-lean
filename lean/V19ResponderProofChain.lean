import V19ResponderProofCodec

/-! Composition on successful branches keeps a failed output explicit for the rest of the clock. -/
namespace OwfCommit.V19ResponderProofChain

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofData V19ResponderProofCompose
open V19ResponderProofOption (encode)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofDriver
open ClassicalInteraction NativeSenderOpening
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19RoutineProofScan (wrap project)
open GraphWire (frame)
open V19ResponderProofCodec (Codec)
open V19ResponderProofOption (byCode failed present)
set_option maxRecDepth 2400


variable {X : Type} {r k d t m : X → ℕ} {u : X → Word} {α β : X → Type}
    {P : ∀ x, Plan (Option (α x)) (d x) (k x)} {a : ∀ x, α x → Word} {b : ∀ x, β x → Word}

theorem chain (Q : ∀ x, Option (α x) → Plan (β x) (d x) (k x))
    (A : Serves r u P t (fun x => encode (a x)))
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (N : Serves r u (fun x => Q x none) m b)
    (Y : ∀ {Z : Type} {s : Z → ℕ} {v : Z → Word} (p : Z → X) (o : ∀ z, α (p z)),
      Access r u s v p → Computes s v (fun z => a (p z) (o z)) →
      Serves s v (fun z => Q (p z) (some (o z))) (fun z => m (p z)) (fun z => b (p z))) :
    Serves r u (fun x => bind (P x) (t x) (Q x)) (fun x => t x+m x) b := by
  apply thenDo Q A K T
  intro U s v p h H _ _ R
  apply V19ResponderProofOption.serves (o := fun y => (P (p y)).output (h y))
    (e := fun y => a (p y)) H.fit R
  · intro Z q w i o B eq C
    refine V19ResponderProofOption.replace (Y _ o (H.trans B) C) ?_ (fun _ => rfl)
    intro z
    exact congrArg (Q (p (i z))) (eq z)
  · intro Z q w i B eq
    refine V19ResponderProofOption.replace (N.pull (H.trans B)) ?_ (fun _ => rfl)
    intro z
    exact congrArg (Q (p (i z))) (eq z)

theorem branchMap (f : ∀ x, Option (α x) → β x)
    (A : Serves r u P t (fun x => encode (a x)))
    (N : Computes r u (fun x => b x (f x none)))
    (Y : ∀ {Z : Type} {s : Z → ℕ} {v : Z → Word} (p : Z → X) (o : ∀ z, α (p z)),
      Access r u s v p → Computes s v (fun z => a (p z) (o z)) →
      Computes s v (fun z => b (p z) (f (p z) (some (o z))))) :
    Serves r u (fun x => V19ResponderProofLocal.map (P x) (f x)) t b := by
  apply transform f A
  intro U s v p o H B
  apply byCode (o := o) (e := fun y => a (p y)) H.fit B
  · intro Z i l eq C
    apply (Y _ l (H.restrict i) C).output
    intro z
    simp only [eq]
  · intro Z i eq
    apply ((H.restrict i).get N).output
    intro z
    simp only [eq]

theorem lift (f : ∀ x, α x → β x) (fit : Fits r u)
    (A : Serves r u P t (fun x => encode (a x)))
    (Y : ∀ {Z : Type} {s : Z → ℕ} {v : Z → Word} (p : Z → X) (o : ∀ z, α (p z)),
      Access r u s v p → Computes s v (fun z => a (p z) (o z)) →
      Computes s v (fun z => b (p z) (f (p z) (o z)))) :
    Serves r u (fun x => V19ResponderProofLocal.map (P x) (Option.map (f x))) t
      (fun x => encode (b x)) := by
  apply branchMap (fun x => Option.map (f x)) A (literal fit [false])
  intro Z s v p o H C
  exact present (e := fun z => b (p z)) (f := fun z => f (p z) (o z)) H.fit (Y p o H C)


end
end OwfCommit.V19ResponderProofChain

