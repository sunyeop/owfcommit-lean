import V19CampaignProofSupport
import V19ResponderProofOption
import V19RoutineProofScan

/-! Carry an unchanged choice across a generated subroutine. The next routine need only be generated on actual output records of the first. -/
namespace OwfCommit.V19CampaignProofConnect

open ClassicalInteraction
open V19FlowProofPlan (Plan)
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19ResponderProofData (Serves Access)
open V19ResponderProofCompose (thenDo transform fixed)
open V19ResponderProofOption (encode byCode present)
open V19ResponderProofLocal (constant bind)
open V19CampaignProofSupport (Output)
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap project)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d k t s : X → ℕ} {u : X → Word} {α β : X → Type}
  {a : ∀ x, α x → Word} {b : ∀ x, β x → Word}
  {P : ∀ x, Plan (Option (α x)) (d x) (k x)}

theorem attach (Q : ∀ x, Option (α x) → Plan (β x) (d x) (k x))
    (A : Serves r u P s (fun x => encode (a x)))
    (K : Computes r u (digits k)) (S : Computes r u (digits s))
    {empty : ∀ x, β x}
    (none_eq : ∀ x, Q x none = constant (empty x))
    (skip : Computes r u (fun x => b x (empty x)))
    (step : ∀ {Y : Type} {m : Y → ℕ} {v : Y → Word} (f : Y → X)
      (w : ∀ y, α (f y)), Access r u m v f →
      (∀ y, Output (P (f y)) (s (f y)) (some (w y))) →
      Computes m v (fun y => a (f y) (w y)) →
      Serves m v (fun y => Q (f y) (some (w y))) (fun y => t (f y)) (fun y => b (f y))) :
    Serves r u (fun x => bind (P x) (s x) (Q x)) (fun x => s x + t x) b := by
  apply thenDo (m := t) Q A K S
  intro Y m v f h H _ zero read
  apply V19ResponderProofOption.serves (o := fun y => (P (f y)).output (h y))
    (e := fun y => a (f y)) H.fit read
  · intro Z g l j w J eq code
    refine V19ResponderProofOption.replace
      (step _ w (H.trans J) (fun z => ⟨h (j z),zero (j z),eq z⟩) code) ?_ (fun _ => rfl)
    intro z
    exact congrArg (Q _) (eq z)
  · intro Z g l j J eq
    refine V19ResponderProofOption.replace
      (fixed (v := fun z => empty (f (j z))) ((H.trans J).get skip)) ?_ (fun _ => rfl)
    intro z
    exact (congrArg (Q _) (eq z)).trans (none_eq _)

def saved {A B : Type} (first : A → Word) (next : B → Word) (x : A × B) :=
  frame (first x.1) ++ next x.2

theorem carry {w : ∀ x, β x} (A : Serves r u P s (fun x => encode (a x)))
    (B : Computes r u (fun x => b x (w x))) :
    Serves r u (fun x => V19ResponderProofLocal.map (P x) (Option.map (Prod.mk (w x)))) s
      (fun x => encode (saved (b x) (a x))) := by
  apply transform (fun x => Option.map (Prod.mk (w x))) A
  intro Y m v f o H code
  apply byCode (o := o) (e := fun y => a (f y)) H.fit code
  · intro Z j x eq C
    let fit := H.fit.restrict j
    have seen := cat fit (wrap fit ((H.get B).restrict j)) C
    apply (present (e := fun z => saved (b (f (j z))) (a (f (j z))))
      (f := fun z => (w (f (j z)),x z)) fit seen).output
    intro z
    rw [eq z]
    rfl
  · intro Z j eq
    apply (literal (H.fit.restrict j) [false]).output
    intro z
    rw [eq z]
    rfl

end

end OwfCommit.V19CampaignProofConnect
