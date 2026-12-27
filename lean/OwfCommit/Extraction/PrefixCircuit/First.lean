import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Recording.Construction.Choice



/-! Compose a guarded choice and a guarded prefix run. The saved choice
and the surviving coordinate are exposed separately to the query. -/
namespace OwfCommit.PrefixCircuit

open StackProgramCode StackProgramCompose
open WordAlgorithmRelease WordAlgorithmChoose WordAlgorithmFlush
open WordAlgorithmCalc WordAlgorithmJoin
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode failed present)
open ResponseSamplerCompose (thenDo transform fixed)
open ResponseSamplerLocal (constant bind)
open MeasuredProgramPlan (Plan)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def saved {α β : Type} (key : α → Word) (payload : β → Word) (z : α × β) :=
  frame (key z.1) ++ payload z.2

section
variable {α β : Type} {d k : ℕ}

def conditional (B : α → β → Plan (Option β) d k) (a : α) (q : Option β) :=
  q.elim (constant none) (B a)

def after (P : Plan (Option β) d k) (s : ℕ) (B : α → β → Plan (Option β) d k) :
    Option α → Plan (Option (α × β)) d k
  | none => constant none
  | some a => ResponseSamplerLocal.map (bind P s (conditional B a)) (Option.map (Prod.mk a))

def composed (U : Plan (Option α) d k) (P : Plan (Option β) d k) (s : ℕ)
    (B : α → β → Plan (Option β) d k) := bind U 4 (after P s B)

end

variable {Y : Type} {r k d s t : Y → ℕ} {u : Y → Word}
    {α β : Y → Type} {key : ∀ i, α i → Word} {code : ∀ i, β i → Word}
    {U : ∀ i, Plan (Option (α i)) (d i) (k i)}
    {P : ∀ i, Plan (Option (β i)) (d i) (k i)}
    {B : ∀ i, α i → β i → Plan (Option (β i)) (d i) (k i)}

theorem pair_code {a : ∀ i, α i} {b : ∀ i, Option (β i)}
    (input : Fits r u) (A : Computes r u (fun i => key i (a i)))
    (D : Computes r u (fun i => encode (code i) (b i))) :
    Computes r u (fun i => encode (saved (key i) (code i)) ((b i).map (Prod.mk (a i)))) := by
  apply byCode (e := code) (o := b) input D
  · intro Z f w e C
    have H := input.restrict f
    apply (present (e := fun x => saved (key (f x)) (code (f x)))
      (f := fun x => (a (f x),w x)) H (cat H (wrap H (A.restrict f)) C)).output
    intro i
    simp only [e,Option.map_some]
  · intro Z f e
    exact (literal (input.restrict f) [false]).output fun i => by simp only [e]; rfl

def Work (r : Y → ℕ) (u : Y → Word) (B : ∀ i, α i → β i → Plan (Option (β i)) (d i) (k i))
    (t : Y → ℕ) (key : ∀ i, α i → Word) (code : ∀ i, β i → Word) : Prop :=
  ∀ {Z : Type} {w : Z → ℕ} {v : Z → Word} (f : Z → Y)
    (a : ∀ x, α (f x)) (b : ∀ x, β (f x)), Access r u w v f →
    Computes w v (fun x => key (f x) (a x)) → Computes w v (fun x => code (f x) (b x)) →
    Serves w v (fun x => B (f x) (a x) (b x)) (fun x => t (f x))
      (fun x => encode (code (f x)))

theorem prepare_serves {a : ∀ i, α i} (_input : Fits r u)
    (K : Computes r u (digits k)) (S : Computes r u (digits s))
    (choice : Computes r u (fun i => key i (a i)))
    (run : Serves r u P s (fun i => encode (code i)))
    (W : Work r u B t key code) :
    Serves r u (fun i => after (P i) (s i) (B i) (some (a i)))
      (fun i => s i+t i) (fun i => encode (saved (key i) (code i))) := by
  have go : Serves r u (fun i => bind (P i) (s i) (conditional (B i) (a i)))
      (fun i => s i+t i) (fun i => encode (code i)) := by
    apply thenDo (m := t) (fun i => conditional (B i) (a i)) run K S
    intro Z w v f h H _ _ D
    apply ResponseSamplerOption.serves (o := fun x => (P (f x)).output (h x))
      (e := fun x => code (f x)) H.fit D
    · intro L R V l b A eq Q
      simp only [eq]
      exact W (f ∘ l) (fun i => a (f (l i))) b (H.trans A) (A.get (H.get choice)) Q
    · intro L R V l A eq
      simp only [eq]
      exact failed A.fit
  exact transform (fun i => Option.map (Prod.mk (a i))) go
    (fun f o H h => pair_code (key := fun x => key (f x)) (code := fun x => code (f x))
      (a := fun x => a (f x)) (b := o) H.fit (H.get choice) h)

theorem composed_serves (input : Fits r u)
    (K : Computes r u (digits k)) (S : Computes r u (digits s))
    (picker : Serves r u U (fun _ => 4) (fun i => encode (key i)))
    (run : Serves r u P s (fun i => encode (code i)))
    (W : Work r u B t key code) :
    Serves r u (fun i => composed (U i) (P i) (s i) (B i))
      (fun i => 4+(s i+t i)) (fun i => encode (saved (key i) (code i))) := by
  apply thenDo (m := fun i => s i+t i) (fun i => after (P i) (s i) (B i))
    picker K (number input 4)
  intro Z w v f h H _ _ D
  apply ResponseSamplerOption.serves (o := fun x => (U (f x)).output (h x))
    (e := fun x => key (f x)) H.fit D
  · intro L R V l a A eq G
    simp only [eq]
    refine prepare_serves (a := a) A.fit (A.get (H.get K)) (A.get (H.get S))
      G (run.pull (H.trans A)) ?_
    intro M m z p b u J B₀ U₀
    exact W (f ∘ l ∘ p) b u ((H.trans A).trans J) B₀ U₀
  · intro L R V l A eq
    simp only [eq,after]
    exact failed A.fit

end
end OwfCommit.PrefixCircuit
