import OwfCommit.Recording.Construction.Support
import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Machines.WordAlgorithms.Scan

/-! Carry an unchanged choice across a generated subroutine. The next routine need only be generated on actual output records of the first. -/
namespace OwfCommit.RecorderConstructionConnect

open ClassicalInteraction
open MeasuredProgramPlan (Plan)
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (thenDo transform fixed)
open ResponseSamplerOption (encode byCode present)
open ResponseSamplerLocal (constant bind)
open RecorderConstructionSupport (Output)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap project)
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
  apply ResponseSamplerOption.serves (o := fun y => (P (f y)).output (h y))
    (e := fun y => a (f y)) H.fit read
  · intro Z g l j w J eq code
    refine ResponseSamplerOption.replace
      (step _ w (H.trans J) (fun z => ⟨h (j z),zero (j z),eq z⟩) code) ?_ (fun _ => rfl)
    intro z
    exact congrArg (Q _) (eq z)
  · intro Z g l j J eq
    refine ResponseSamplerOption.replace
      (fixed (v := fun z => empty (f (j z))) ((H.trans J).get skip)) ?_ (fun _ => rfl)
    intro z
    exact (congrArg (Q _) (eq z)).trans (none_eq _)

def saved {A B : Type} (first : A → Word) (next : B → Word) (x : A × B) :=
  frame (first x.1) ++ next x.2

theorem carry {w : ∀ x, β x} (A : Serves r u P s (fun x => encode (a x)))
    (B : Computes r u (fun x => b x (w x))) :
    Serves r u (fun x => ResponseSamplerLocal.map (P x) (Option.map (Prod.mk (w x)))) s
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

end OwfCommit.RecorderConstructionConnect
