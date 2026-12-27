import OwfCommit.Recording.TrialSubspace.Relation
import OwfCommit.Recording.TrialSubspace.Repair
import OwfCommit.Recording.TrialSubspace.Mask

/-! Invariance under a change of Kraus representation. Both the repair
and the final discard act on the original sender for every observable. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d : ℕ} {X : Type} [Fintype X] {I J : Instrument X d} {p : X → Bool}

private theorem cleanup_agree (P : Projection d) (h : Same I J)
    (M : Operator (localDim I)) (N : Operator (localDim J)) (a : Agree I J p M N)
    (n : ℕ) (b : Bool) :
    Agree I J p
      (ipull (cleanup (observed I P) (good I p) n b) (fun _ => M))
      (ipull (cleanup (observed J P) (good J p) n b) (fun _ => N)) := by
  induction n generalizing b with
  | zero => simpa only [cleanup, pull_pure] using a
  | succ n ih =>
    cases b with
    | true => simpa only [cleanup, pull_pure] using a
    | false =>
      simp only [cleanup, pull_seq]
      exact observed_pull P h _ _ (fun _ => good_pull _ _ ih)

private theorem restore_agree (P : Projection d) (h : Same I J)
    (M : Operator (localDim I)) (N : Operator (localDim J)) (a : Agree I J p M N)
    (n : ℕ) :
    Agree I J p
      (ipull (restoreWork (good I p) (observed I P) n) (fun _ => M))
      (ipull (restoreWork (good J p) (observed J P) n) (fun _ => N)) := by
  rw [restoreWork, restoreWork, pull_seq, pull_seq]
  exact good_pull _ _ (cleanup_agree P h M N a n)

private theorem unit_pull (I : Instrument X d) (P : Projection d) (p : X → Bool)
    (n : ℕ) (E : Unit → Operator d) :
    ipull (unitRepair I P p n) E =
      (init I)ᴴ * ipull (restoreWork (good I p) (observed I P) n)
        (fun _ => exitEffect I (E ())) * init I := by
  rw [unitRepair, surround_pull, pull_seq]
  simp only [gate_pull, exitEffect]

private theorem live_pull (A : Instrument Unit d) (E : Bool → Operator d) :
    ipull (live A) E = ipull A (fun _ => E true) := by
  unfold ipull
  symm
  rw [Fintype.sum_bool, Fintype.sum_unique]
  symm
  change (∑ j, (A.kraus () j)ᴴ * E true * A.kraus () j) + (∑ _ : Fin 0, _) = _
  have empty (f : Fin 0 → Operator d) : ∑ i, f i = 0 := by simp
  rw [empty, add_zero]

theorem Same.unit_repair (h : Same I J) (P : Projection d) (p : X → Bool) (n : ℕ) :
    Same (unitRepair I P p n) (unitRepair J P p n) := by
  intro E
  rw [unit_pull, unit_pull]
  exact (restore_agree P h _ _ (h.exit p (E ())) n).input

theorem Same.repair (h : Same I J) (P : Projection d) (p : X → Bool) (n : ℕ) :
    Same (repair I P p n) (repair J P p n) := by
  intro E
  change ipull (live (unitRepair I P p n)) E = ipull (live (unitRepair J P p n)) E
  rw [live_pull, live_pull]
  exact h.unit_repair P p n _

open HeavyWorkspaceSender (Layout instrument)
open private OwfCommit.HeavyWorkspaceSender.Layout.left_entry from OwfCommit.Recording.HeavySources.WorkspaceSender

variable {w : ℕ}

private def block (L : Layout d w) (s t : Fin w) (M : Operator L.dim) : Operator d :=
  M.submatrix (fun i => L.coordinates.symm (i,s)) (fun j => L.coordinates.symm (j,t))

private theorem on_block (L : Layout d w) (s t : Fin w) (K : Operator d) (M : Operator L.dim) :
    block L s t ((L.extend L K)ᴴ * M * (L.extend L K)) = Kᴴ * block L s t M * K := by
  ext i j : 1
  rw [block, Matrix.submatrix_apply, Matrix.mul_apply, ← L.coordinates.symm.sum_comp,
    Fintype.sum_prod_type, Layout.extend_adj]
  simp only [OwfCommit.HeavyWorkspaceSender.Layout.left_entry, Layout.extend_entry,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, block, Matrix.submatrix_apply]

private theorem block_sum {A : Type} [Fintype A] (L : Layout d w) (s t : Fin w)
    (f : A → Operator L.dim) : block L s t (∑ i, f i) = ∑ i, block L s t (f i) := by
  ext i j : 1
  simp only [block, Matrix.sum_apply, Matrix.submatrix_apply]

theorem Same.active (h : Same I J) (L : Layout d w) :
    Same (instrument L I) (instrument L J) := by
  intro E
  ext a b : 1
  obtain ⟨⟨i,s⟩,rfl⟩ := L.coordinates.symm.surjective a
  obtain ⟨⟨j,t⟩,rfl⟩ := L.coordinates.symm.surjective b
  change block L s t (ipull (instrument L I) E) i j = block L s t (ipull (instrument L J) E) i j
  simp only [ipull, instrument, block_sum, on_block]
  exact congrFun (congrFun (h (fun x => block L s t (E x))) i) j

end
end OwfCommit.TrialSubspace
