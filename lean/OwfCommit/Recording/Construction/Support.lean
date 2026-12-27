import OwfCommit.Recording.ResponseSampler.Link

/-! Sequential composition only needs a fixed implementation on outputs of the first device. Outside those outputs a relation witness suffices. -/
namespace OwfCommit.RecorderConstructionSupport

open ClassicalInteraction Matrix
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan Bounded eval)
open ResponseSamplerLocal (bind constant eval_bind eval_constant)
open ResponseSamplerLink (Relation Live Final)
open ResponseSamplerEmbed (Realizes Reads pull_constant)
open EffectBound (pull pull_continueWith)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {d D k t s : ℕ}

theorem eval_congr {α : Type} (P : Plan α D k) (t : ℕ) {E F : α → Operator D}
    (h : ∀ a : List (Bits k), a.length = t → E (P.output a) = F (P.output a)) :
    eval P t [] E = eval P t [] F := by
  suffices go : ∀ i (u : List (Bits k)), u.length + i = t → eval P i u E = eval P i u F from go t [] (by simp)
  intro i
  induction i with
  | zero => exact fun u eq => h u eq
  | succ i ih =>
    intro u eq
    have step (x : Bits k) := ih (u ++ [x]) (by simp; omega)
    rw [eval,eval]
    cases P.word u <;> simp only [step]

def Output {α : Type} (P : Plan α D k) (t : ℕ) (a : α) : Prop :=
  ∃ h, List.length h = t ∧ P.output h = a

variable {e : Fin d ↪ Fin D}

def expand (e : Fin d ↪ Fin D) (A : Operator d) : Operator D := Matrix.of fun i j =>
  if a : ∃ u, e u = i then
    if b : ∃ v, e v = j then A a.choose b.choose else 0
  else 0

theorem shrink (e : Fin d ↪ Fin D) (A : Operator d) : (expand e A).submatrix e e = A := by
  ext i j : 1
  have a : ∃ u, e u = e i := ⟨i,rfl⟩
  have b : ∃ u, e u = e j := ⟨j,rfl⟩
  simp only [Matrix.submatrix_apply,expand,Matrix.of_apply,dite_eq_left a,dite_eq_left b,
    e.injective a.choose_spec,e.injective b.choose_spec]

theorem realizes {P : Plan X D k} {W : Program X d} {Q : X → Plan Y D k}
    {V : X → Program Y d} (pre : Realizes e P t W)
    (post : ∀ x, Output P t x → Realizes e (Q x) s (V x)) :
    Realizes e (bind P t Q) (t+s) (W.continueWith V) := by
  intro E
  rw [eval_bind,pull_continueWith]
  let U := fun x => pull (V x) (fun y => (E y).submatrix e e)
  let B := fun x => if Output P t x then eval (Q x) s [] E else expand e (U x)
  have same : eval P t [] (fun x => eval (Q x) s [] E) = eval P t [] B :=
    eval_congr P t fun a ha => (ite_eq_left (show Output P t (P.output a) from ⟨a,ha,rfl⟩)).symm
  rw [same,pre]
  apply congrArg (pull W)
  funext x
  dsimp only [B]
  split
  · exact post x ‹_› E
  · exact shrink e (U x)

variable {R S T : Relation d D} {P : Plan (Option X) D k} {W : Program (Option X) d}
    {Q : Option X → Plan (Option Y) D k} {V : Option X → Program (Option Y) d}

/-- For an unused label it suffices to have some related effect.
There is no requirement that the actual implementation run there. -/
theorem supported (pre : Live R S id P t W)
    (A : Option X → Operator d) (B : Option X → Operator D) (a : A none = 0) (b : B none = 0)
    (used : ∀ x, Output P t (some x) → S (A (some x)) (B (some x)))
    (off : ∀ x, ∃ M, S (A (some x)) M) :
    R (pull W A) (eval P t [] B) := by
  choose M hM using off
  let B' : Option X → Operator D := fun
    | none => B none
    | some x => if Output P t (some x) then B (some x) else M x
  have eq : eval P t [] B = eval P t [] B' := by
    apply eval_congr
    intro h ht
    cases e : P.output h with
    | none => rfl
    | some x => exact (ite_eq_left (show Output P t (some x) from ⟨h,ht,e⟩)).symm
  rw [eq]
  apply pre A B' a b
  intro x
  simp only [id_eq,B']
  split
  · exact used x ‹_›
  · exact hM x

theorem next_live (pre : Live R S id P t W)
    (v : V none = Program.pure none _) (q : Q none = constant none)
    (post : ∀ x, Output P t (some x) → Live S T id (Q (some x)) s (V (some x)))
    (off : ∀ x, ∃ (k' s' : ℕ) (P' : Plan (Option Y) D k'), Live S T id P' s' (V (some x))) :
    Live R T id (bind P t Q) (t+s) (W.continueWith V) := by
  intro A B a b h
  rw [pull_continueWith,eval_bind]
  apply supported pre _ _ (by rw [v,pull_constant,a]) (by rw [q,eval_constant,b])
  · exact fun x hx => post x hx A B a b h
  · intro x
    obtain ⟨_,_,_,valid⟩ := off x
    exact ⟨_,valid A B a b h⟩

theorem next_final (pre : Live R S id P t W)
    (v : V none = Program.pure none _) (q : Q none = constant none)
    (post : ∀ x, Output P t (some x) → Final S (Q (some x)) s (V (some x)))
    (off : ∀ x, ∃ (k' s' : ℕ) (P' : Plan (Option Y) D k'), Final S P' s' (V (some x))) :
    Final R (bind P t Q) (t+s) (W.continueWith V) := by
  intro test ht
  rw [pull_continueWith,eval_bind]
  apply supported pre _ _ (by simp [v,pull_constant,ht]) (by simp [q,ht])
  · exact fun x hx => post x hx test ht
  · intro x
    obtain ⟨_,_,_,valid⟩ := off x
    exact ⟨_,valid test ht⟩

end

end OwfCommit.RecorderConstructionSupport
