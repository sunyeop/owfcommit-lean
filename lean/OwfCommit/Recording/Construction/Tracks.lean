import OwfCommit.Recording.Construction.Silence

/-! Realization on a subspace forces vanishing of all events missing from the finite plan on that subspace. -/
namespace OwfCommit.RecorderConstructionTracks

open ClassicalInteraction Matrix
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan Bounded eval)
open ResponseSamplerLocal (bind constant eval_bind eval_constant)
open ResponseSamplerLink (Relation Live Final)
open ResponseSamplerEmbed (Realizes Reads pull_constant)
open EffectBound (pull pull_continueWith)
open scoped Classical
open RecorderConstructionSupport (Output eval_congr)
open ResponseSamplerSubset (Tracks)
open MeasuredProgramEvents (eval_zero)
open RecorderConstructionSilence (mark same_column)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d D k t : ℕ} {X : Type}

def Congruent (R : Relation d D) : Prop :=
  ∀ A B M F, R A B → R M 0 → (∀ i j, M j j = 0 → F i j = A i j) → R F B

theorem tracks {R S : Relation d D} {P : Plan (Option X) D k}
    {W : Program (Option X) d}
    (h : Live R S id P t W) (pre : Congruent R) (sz : S 0 0) (so : S 1 1) :
    Tracks R S id (fun x => Output P t (some x)) P t W := by
  let bad : Option X → Prop := fun x => x ≠ none ∧ ¬ Output P t x
  have clean (a : List (Bits k)) (ha : a.length = t) : ¬ bad (P.output a) :=
    fun hbad => hbad.2 ⟨a,ha,rfl⟩
  have z : eval P t [] (mark bad) = 0 := by
    refine (eval_congr P t (F := fun _ => 0) ?_).trans (eval_zero P t [])
    intro a ha
    exact ite_eq_right (clean a ha)
  have miss : R (pull W (mark bad)) 0 := by
    rw [← z]
    apply h _ _ (by simp [mark,bad]) (by simp [mark,bad])
    intro x
    simp only [id_eq,mark]
    split
    · exact so
    · exact sz
  intro A B ha hb good
  let E := fun x => if bad x then (0 : Operator d) else A x
  let F := fun x => if bad x then (0 : Operator D) else B x
  have valid : R (pull W E) (eval P t [] F) := by
    apply h _ _ (by simp [E,ha]) (by simp [F,hb])
    intro x
    dsimp only [id_eq,E,F]
    split
    · exact sz
    · rename_i ok
      exact good x (by
        by_contra hn
        exact ok ⟨by simp,hn⟩)
  have eq : eval P t [] F = eval P t [] B :=
    eval_congr P t (fun a ha => ite_eq_right (clean a ha))
  rw [eq] at valid
  apply pre _ _ _ _ valid miss
  intro i j zero
  exact same_column W bad i j zero (fun x hx => (ite_eq_right hx).symm)

end

end OwfCommit.RecorderConstructionTracks
