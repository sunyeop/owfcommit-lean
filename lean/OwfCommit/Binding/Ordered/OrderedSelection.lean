import OwfCommit.Recording.Coverage.PendingSelection

/-! Use a single native challenge after sampling a padded selector and
running the chosen first stage. Stage memory may depend on the selection. -/
namespace OwfCommit.OrderedSelection

open CompilerTarget PublicHashKey PendingSelection
open scoped Classical ENNReal
noncomputable section

variable {F : NativeTargetHash.Family} (n : ℕ) {J : ℕ} {M : Fin J → Type}

abbrev Memory (M : Fin J → Type) := Option (Σ j, M j)

variable (dummy : Bits (F.width n))
  (start : (j : Fin J) → PMF (Bits (F.width n) × M j))
  (finish : (j : Fin J) → Index.Keys F n → Bits (F.width n) → M j → PMF (Option (Bits (F.width n))))

/-- The padded position and the chosen stage-one target precede the key. -/
def first : PMF (Bits (F.width n) × Memory M) :=
  (select J).bind fun
    | none => PMF.pure (dummy,none)
    | some j => (start j).map fun out => (out.1,some ⟨j,out.2⟩)

/-- Continue only the selected stage. Padding returns no candidate. -/
def second (key : Index.Keys F n) (target : Bits (F.width n)) : Memory M → PMF (Option (Bits (F.width n)))
  | none => PMF.pure none
  | some ⟨j,m⟩ => finish j key target m

def experiment : PMF Bool :=
  (first n dummy start).bind fun out =>
    (Index.keys F n).bind fun key =>
      (second n finish key out.1 out.2).map (accepts (F.shiftedHash n key) out.1)

def trial (j : Fin J) : PMF Bool :=
  (start j).bind fun out =>
    (Index.keys F n).bind fun key =>
      (finish j key out.1 out.2).map (accepts (F.shiftedHash n key) out.1)

/-- The single two-stage experiment gives each actual position exactly its
padded weight and always rejects on unused positions. -/
theorem experiment_mixture : experiment n dummy start finish =
    paddedTrial false (trial n start finish) := by
  unfold experiment first paddedTrial
  rw [PMF.bind_bind]
  congr 1
  funext position
  cases position with
  | none => simp [second,PMF.pure_bind,PMF.pure_map,accepts,PMF.bind_const]
  | some j => simp only [PMF.bind_map]; rfl

theorem experiment_sum : (∑ j, (trial n start finish j true).toReal) =
    (padded J : ℝ) * (experiment n dummy start finish true).toReal := by
  rw [experiment_mixture]
  exact paddedTrial_mass false true (by decide) _

end
end OwfCommit.OrderedSelection
