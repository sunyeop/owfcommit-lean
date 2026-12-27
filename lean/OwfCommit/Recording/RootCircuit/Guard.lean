import OwfCommit.Recording.RootCircuit.Post
import OwfCommit.Recording.RootCircuit.Dual
import OwfCommit.Recording.TrialSubspace.Transport

/-! Off-guard trials halt with the unmodified sender. The common rank
padding of a mode family preserves all branch maps. -/
namespace OwfCommit.RootCircuitGuard

open ClassicalInteraction NativeSenderOpening Matrix
open MeasuredProgramPlan (Plan eval)
open RepairOperation (Exact ipull)
open TrialSubspace (Run Same)
open ResponseSamplerLocal (constant eval_constant bounded_constant)
open HeavyCommonWorkspace (pad atPrefix)
open RootCircuitDual (trace_ext trace_pull)
open TrialDilation (halt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] {d D k t : ℕ}

theorem same (J : Instrument X d) (width : X → ℕ) (fits : ∀ x, J.rank x ≤ width x) :
    Same J (pad J width fits) := by
  intro E
  apply trace_ext
  intro ρ
  rw [trace_pull,trace_pull]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun B => (E x * B).trace) (HeavyCommonWorkspace.branch J width fits x ρ).symm

theorem padded {U : Type} [Fintype U] (J : U → Instrument X d) (a : U)
    (e : Fin d ↪ Fin D) (P : Plan X D k) (ok : Exact e P t (J a)) :
    Exact e P t (atPrefix J a) :=
  (same _ _ (HeavyCommonWorkspace.rank_le J a)).exact ok

def gated (guard : Prop) [Decidable guard] (abort : X) (Q : Run X D k t) : Run X D k t :=
  if guard then Q else ⟨constant abort,bounded_constant t abort⟩

theorem guarded {U : Type} [Fintype U] (J : U → Instrument X d) (a : U)
    (e : Fin d ↪ Fin D) (guard : Prop) [Decidable guard] (abort : X) (Q : Run X D k t)
    (yes : guard → Exact e Q.plan t (J a))
    (no : ¬guard → J a = halt abort d) :
    Exact e (gated guard abort Q).plan t (atPrefix J a) := by
  apply padded
  by_cases h : guard
  · rw [gated,ite_eq_left h]
    exact yes h
  · rw [gated,ite_eq_right h,no h]
    intro E
    simp only [eval_constant,TerminalLiftSource.halt_pull]

end
end OwfCommit.RootCircuitGuard
