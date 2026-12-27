import OwfCommit.Recording.RootCircuit.Forward

/-! A physically evaluated predicate can depend on the saved estimate.
The controller's verdict wire records it while all fine history bits stay
available. Changing that predicate does not change any Kraus product. -/
namespace OwfCommit.RootCircuitVerdict

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open MeasuredProgramPlan RepairOperation RootCircuitHistory AdaptivePath
open SimulationBranchSpec (start finish Realization)
open SimulationBranchTree (traces)
open ProverResponseLaw (insert)
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d D k t : ℕ} {X : Type} (P : Plan X D k) (test : X → Bool)

abbrev controller (_ : Bits 0) := detect P test

theorem ignore_test (n : ℕ) (h : List (Bits k)) :
    traces (detect P test) n h = traces (allSteps P) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [traces,traces]
    simp only [allSteps,detect] at *
    cases P.word h <;> simp only [ih]

variable {W : PhysicalWorkspace.Program D}
  (R : Realization W (controller P test) t)

abbrev T := traces (detect P test) t []

def raw : (T (t := t) P test).Path ↪ Fin (2^W.bits) where
  toFun p := SimulationBranchColumns.index R ⟨default,p⟩
  inj' := by
    intro p q eq
    exact eq_of_heq (Sigma.mk.inj ((SimulationBranchColumns.index R).injective eq)).2

private theorem no_draw {Y : Type} [AddCommMonoid Y] (f : Bits 0 → Y) :
    ∑ x, f x = f default := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

theorem raw_columns :
    run W.forward * insert (start W) =
      ∑ p, insert (finish W (raw P test R p)) * (T (t := t) P test).product p := by
  rw [SimulationBranchColumns.forward R,Fintype.sum_sigma,no_draw]
  simp only [SimulationBranchColumns.amplitude,pow_zero,one_smul]
  rfl

abbrev flagged (T : Tree (List (Bits k)) D) (j : T.Path ↪ Fin (2^W.bits)) :=
  ∀ p, (PermutationDecoder.binary W.bits).symm (j p) ⟨0,W.positive⟩ =
    test (P.output (T.outcome p))

theorem raw_flag : flagged P test (W := W) (T (t := t) P test) (raw P test R) := by
  intro p
  exact SimulationBranchColumns.flag_index R ⟨default,p⟩

variable [Fintype X] (e : Fin d ↪ Fin D) (I : Instrument X d) (ok : Exact e P t I)

include ok in
private theorem transport (U : Tree (List (Bits k)) D) (he : U = tree P t)
    (j : U.Path ↪ Fin (2^W.bits)) (g : flagged P test (W := W) U j)
    (c : run W.forward * insert (start W) =
      ∑ p, insert (finish W (j p)) * U.product p) :
    ∃ tag : Fine P t ↪ Fin (2^W.bits), flagged P test (W := W) (tree P t) tag ∧
      run W.forward * insert (e.trans (start W)) =
        ∑ p, insert (e.trans (finish W (tag p))) * small P e t p := by
  subst U
  refine ⟨j,g,?_⟩
  rw [← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,c,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.mul_assoc,RootCircuitForward.path_map P e I ok,
    ← Matrix.mul_assoc,OwfCommit.NPLocalResponse.insert_comp]

include ok R in
theorem columns :
    ∃ tag : Fine P t ↪ Fin (2^W.bits), flagged P test (W := W) (tree P t) tag ∧
      run W.forward * insert (e.trans (start W)) =
        ∑ p, insert (e.trans (finish W (tag p))) * small P e t p :=
  transport P test e I ok (T (t := t) P test) (ignore_test P test t [])
    (raw P test R) (raw_flag P test R) (raw_columns P test R)

end
end OwfCommit.RootCircuitVerdict
