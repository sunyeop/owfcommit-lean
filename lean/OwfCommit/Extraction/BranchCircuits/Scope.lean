import OwfCommit.Extraction.BranchCircuits.Data
import OwfCommit.Recording.ResponseSampler.Subset

/-! A finite plan needs the prescribed continuation only on labels that
can be reported. On other labels any matrix satisfying the relation
will do, even if its existence uses a larger workspace. -/
namespace OwfCommit.BranchCircuitScope

open ClassicalInteraction
open MeasuredProgramPlan (Plan Bounded eval)
open ResponseSamplerLocal (constant bind eval_bind eval_map eval_constant
  bounded_bind_of_output bounded_constant)
open ResponseSamplerLink (Relation Live)
open HeavyParentInstrument (Program)
open EffectBound (pull)
open ResponseSamplerEmbed (pull_constant pull_route)
open HonestSuffixCode (Point point)
open RecorderConstructionNode (Row History tick next extend action later Nodes)
open RecorderConstructionBranch (Body run)
open BranchCircuitData (Reached)
open CHVIdealStrategy (branch)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {α : Type} {d D k t : ℕ} {R : Relation d D}

def Possible (R : Relation d D) (U : Program (Option α) d) : Prop :=
  ∀ A : Option α → Operator d, A none = 0 → (∀ x, ∃ B, R (A (some x)) B) →
    ∃ V, R (pull U A) V

theorem possible {P : Plan (Option α) D k} {U : Program (Option α) d}
    (live : Live R R id P t U) : Possible R U := by
  intro A a h
  choose B r using h
  exact ⟨_,live A (fun z => z.elim 0 B) a rfl r⟩

theorem reached {P : Plan (Option α) D k} {U : Program (Option α) d}
    (live : Live R R id P t U) (A : Option α → Operator d) (B : Option α → Operator D)
    (a : A none = 0) (b : B none = 0)
    (wide : ∀ x, ∃ C, R (A (some x)) C)
    (link : ∀ x, (∃ h : List (Bits k), h.length = t ∧ P.output h = some x) → R (A (some x)) (B (some x))) :
    R (pull U A) (eval P t [] B) := by
  let occurs := fun x => ∃ h : List (Bits k), h.length = t ∧ P.output h = some x
  choose C c using wide
  let V := fun z : Option α => z.elim 0 fun x => if occurs x then B (some x) else C x
  have same : eval P t [] B = eval P t [] V := by
    apply ResponseSamplerSubset.eval_eq
    intro h len
    cases eq : P.output h with
    | none => exact b
    | some x => exact (ite_eq_left (show occurs x from ⟨h,len,eq⟩)).symm
  rw [same]
  apply live _ _ a rfl
  intro x
  change R (A (some x)) (if occurs x then B (some x) else C x)
  split
  · exact link x (by assumption)
  · exact c x


theorem tail {m w pos j c : ℕ} (H : Reached m w (pos+1) j c) :
    Reached (m+1) w pos j c := by
  unfold Reached at *
  omega

theorem head (m w pos : ℕ) : Reached (m+1) w pos pos (w+m) := by
  unfold Reached
  omega

variable {Q : Type}

def Available (R : Relation d D) (N : Nodes Q d) (m w pos : ℕ) : Prop :=
  ∀ j c, Reached m w pos j c → ∀ q b y, Possible R (action N j c q b y)

variable {N : Nodes Q d} {m w pos : ℕ}

theorem following (a : Available R N (m+1) w pos) : Available R N m w (pos+1) :=
  fun j c reach => a j c (tail reach)

theorem continueWith (a : Available R N m w pos)
    (s : Fin (m+1)) (y : Bits (w+m)) (q : Q) : Possible R (branch N m w pos s y q) := by
  induction m generalizing pos q with
  | zero =>
    intro A _ h
    rw [RecorderConstructionNode.zero,pull_constant]
    exact h _
  | succ m ih =>
    intro A h z
    rw [RecorderConstructionNode.step]
    apply a pos (w+m) (head ..) q (tick s) y
    · rw [later,pull_constant,h]
    · rintro ⟨x,b,u,v⟩
      simp only [later,pull_route]
      apply ih (following a) (next s) (Fin.tail v) u
      · exact h
      · exact fun i => z (extend x b i)

end
end OwfCommit.BranchCircuitScope
