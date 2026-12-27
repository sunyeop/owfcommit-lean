import OwfCommit.Extraction.QuerySuffix.Support
import OwfCommit.Circuits.MeasuredPrograms.ExtendCode
import OwfCommit.Recording.ResponseSampler.Mass
import OwfCommit.Recording.ResponseSampler.Option

/-! Extend an ordinary sender computation to the two-bank layout,
then fill the remaining public clock with idle steps. -/
namespace OwfCommit.QuerySuffixPad

open ClassicalInteraction Matrix
open MeasuredProgramPlan (Plan Bounded eval)
open MeasuredProgramExtend (extend eval_extend)
open ResponseSamplerMass (padTo bounded_pad eval_pad)
open ResponseSamplerLink (Relation Live)
open HeavyParentInstrument (Program)
open QuerySuffixSupport (restrict)
open TrialWireValid (start)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open ResponseSamplerData (Serves)
open ResponseSamplerLocal (constant)
open ResponseSamplerCompose (thenDo fixed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

section
variable {α X : Type} {p k d t s : ℕ}

def pad (l r : ℕ) (P : Plan α (2^p) k) (t : ℕ) :=
  padTo (extend l r P) t

theorem output (l r : ℕ) (P : Plan α (2^p) k) (t : ℕ) (h : List (Bits k)) :
    (pad l r P t).output h = P.output (h.take t) := rfl

theorem pad_bounded (l r : ℕ) {P : Plan α (2^p) k} (le : t ≤ s) (ok : Bounded P t) :
    Bounded (pad l r P t) s :=
  bounded_pad le (MeasuredProgramExtend.bounded l r P ok)

theorem pad_live (l r : ℕ) {R S : Relation d (2^p)} {f : X → α}
    {P : Plan (Option α) (2^p) k} {W : Program (Option X) d}
    (le : t ≤ s) (ok : Live R S f P t W) :
    Live (restrict R (start (p := p) rfl l r)) (restrict S (start (p := p) rfl l r))
      f (pad l r P t) s W := by
  intro A B a b h
  unfold restrict pad
  rw [eval_pad le,eval_extend]
  exact ok A _ a (by rw [b]; rfl) h

end

variable {X : Type} {r p l j k s t d : X → ℕ} {u : X → Word}
    {α : X → Type} {enc : ∀ x, α x → Word}

theorem serves_padTo {P : ∀ x, Plan (α x) (d x) (k x)}
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (le : ∀ x, t x ≤ s x) (H : Serves r u P t enc) :
    Serves r u (fun x => padTo (P x) (t x)) s enc := by
  have add := thenDo (m := fun x => s x-t x) (b := enc) (fun _ y => constant y) H K T
    (by intro Y a b i h G slots len data; exact fixed data)
  exact ResponseSamplerOption.replace add (fun _ => rfl) (fun x => (Nat.add_sub_of_le (le x)).symm)

theorem pad_serves {P : ∀ x, Plan (α x) (2^p x) (k x)}
    (N : Computes r u (digits p)) (L : Computes r u (digits l)) (J : Computes r u (digits j))
    (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (le : ∀ x, t x ≤ s x) (H : Serves r u P t enc) :
    Serves r u (fun x => pad (l x) (j x) (P x) (t x)) s enc :=
  serves_padTo K T le (MeasuredProgramExtend.serves N L J H)

end
end OwfCommit.QuerySuffixPad
