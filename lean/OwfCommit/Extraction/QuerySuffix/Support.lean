import OwfCommit.Recording.Construction.Support

/-! When a first stage cannot emit a particular label, its continuation
can supply a relation witness from any larger device. Only the common
sender subspace needs to agree. -/
namespace OwfCommit.QuerySuffixSupport

open ClassicalInteraction Matrix
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan eval)
open ResponseSamplerLocal (bind constant eval_bind eval_constant)
open ResponseSamplerLink (Relation Live Final)
open ResponseSamplerEmbed (pull_constant)
open EffectBound (pull pull_continueWith)
open RecorderConstructionSupport (expand shrink Output supported)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {d D₀ D D' k t s : ℕ} {X Y : Type}

def restrict (R : Relation d D₀) (e : Fin D₀ ↪ Fin D) : Relation d D :=
  fun A B => R A (B.submatrix e e)

variable {R T : Relation d D₀} {S : Relation d D}
    (e : Fin D₀ ↪ Fin D) (e' : Fin D₀ ↪ Fin D')

theorem possible {A : Operator d} {B : Operator D'} (h : restrict R e' A B) :
    ∃ M, restrict R e A M := by
  refine ⟨expand e (B.submatrix e' e'),?_⟩
  unfold restrict
  rw [shrink]
  exact h

private theorem change_space {A : Operator d} {B : Operator D} (h : restrict R e A B) :
    restrict R e' A (expand e' (B.submatrix e e)) := by
  unfold restrict
  rw [shrink]
  exact h

private theorem expand_zero : expand e (0 : Operator D₀) = 0 := by
  ext i j : 1
  simp [expand]

variable {P : Plan (Option X) D k} {W : Program (Option X) d}
    {Q : Option X → Plan (Option Y) D k} {V : Option X → Program (Option Y) d}

theorem next_live (pre : Live S (restrict R e) id P t W)
    (v : V none = Program.pure none _) (q : Q none = constant none)
    (post : ∀ x, Output P t (some x) →
      Live (restrict R e) (restrict T e) id (Q (some x)) s (V (some x)))
    (off : ∀ x, ∃ (D' : ℕ) (e' : Fin D₀ ↪ Fin D') (k' s' : ℕ) (P' : Plan (Option Y) D' k'),
      Live (restrict R e') (restrict T e') id P' s' (V (some x))) :
    Live S (restrict T e) id (bind P t Q) (t+s) (W.continueWith V) := by
  intro A B a b h
  rw [pull_continueWith,eval_bind]
  apply supported pre _ _ (by rw [v,pull_constant,a]) (by rw [q,eval_constant,b])
  · exact fun x hx => post x hx A B a b h
  · intro x
    obtain ⟨D',e',k',s',P',valid⟩ := off x
    let B' := fun y => expand e' ((B y).submatrix e e)
    have zero : B' none = 0 := by
      dsimp only [B']
      rw [b]
      exact expand_zero e'
    exact possible e e' (valid A B' a zero fun y => change_space e e' (h y))

theorem next_final (pre : Live S (restrict R e) id P t W)
    (v : V none = Program.pure none _) (q : Q none = constant none)
    (post : ∀ x, Output P t (some x) → Final (restrict R e) (Q (some x)) s (V (some x)))
    (off : ∀ x, ∃ (D' : ℕ) (e' : Fin D₀ ↪ Fin D') (k' s' : ℕ) (P' : Plan (Option Y) D' k'),
      Final (restrict R e') P' s' (V (some x))) :
    Final S (bind P t Q) (t+s) (W.continueWith V) := by
  intro test ht
  rw [pull_continueWith,eval_bind]
  apply supported pre _ _ (by simp [v,pull_constant,ht]) (by simp [q,ht])
  · exact fun x hx => post x hx test ht
  · intro x
    obtain ⟨D',e',k',s',P',valid⟩ := off x
    exact possible e e' (valid test ht)

end
end OwfCommit.QuerySuffixSupport
