import OwfCommit.Arguments.Provers.LocalScoreSum

/-! A shared opening register for a finite family of tests. Each local
preparation enters its own orthogonal block through an isometry. -/
namespace OwfCommit.NPLeafBlocks

open Matrix ProverResponseLaw NPOpeningAttack NPLocalScoreSum
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open private OwfCommit.OpeningMixture.coords from OwfCommit.Opening.OpeningMixture
open private OwfCommit.NPGraphPreparation.place OwfCommit.NPGraphPreparation.place_iso
  from OwfCommit.Arguments.Provers.GraphPreparation
open private OwfCommit.NPLocalScoreSum.branchPlacement OwfCommit.NPLocalScoreSum.place_insert
  OwfCommit.NPLocalScoreSum.scoreOn_place OwfCommit.NPLocalScoreSum.score_zero from OwfCommit.Arguments.Provers.LocalScoreSum
open private OwfCommit.NPOpeningAttack.Preparation.select from OwfCommit.Arguments.Provers.OpeningAttack

variable {ι : Type} [Fintype ι] (leaf : ι → OpeningTest)

local notation "push" => CHVBranchTransport.embed

/-- The shared register carries each leaf's labels and effect. Its
reference state is zero because the actual preparation supplies the state. -/
def test : OpeningTest :=
  OpeningMixture.mix leaf (fun _ => 0) (fun _ => le_rfl) (by simp)

@[simp] theorem test_empty [IsEmpty ι] : (test leaf).dim = 0 := by
  change Fintype.card (Σ i, Fin (leaf i).dim) = 0
  let : IsEmpty (Σ i, Fin (leaf i).dim) := ⟨fun x => isEmptyElim x.1⟩
  simp

def coord (i : ι) : Fin (leaf i).dim ↪ Fin (test leaf).dim :=
  OwfCommit.NPLocalScoreSum.branchPlacement leaf i

def insertion (i : ι) : Matrix (Fin (test leaf).dim) (Fin (leaf i).dim) ℂ :=
  OwfCommit.NPGraphPreparation.place leaf i

theorem insertion_eq (i : ι) : insertion leaf i = ProverResponseLaw.insert (coord leaf i) :=
  OwfCommit.NPLocalScoreSum.place_insert leaf i

theorem insertion_gram (i : ι) : (insertion leaf i)ᴴ * insertion leaf i = 1 :=
  OwfCommit.NPGraphPreparation.place_iso leaf i

private theorem coordinate (i : ι) (a : Fin (leaf i).dim) :
    OwfCommit.OpeningMixture.coords leaf (coord leaf i a) = ⟨i,a⟩ :=
  (OwfCommit.OpeningMixture.coords leaf).apply_symm_apply _

@[simp] theorem transcript_coord (i : ι) (a : Fin (leaf i).dim) :
    (test leaf).transcript (coord leaf i a) = (leaf i).transcript a := by
  let e := OwfCommit.OpeningMixture.coords leaf
  change (leaf (e (coord leaf i a)).1).transcript (e (coord leaf i a)).2 = _
  rw [coordinate]

@[simp] theorem bit_coord (i : ι) (a : Fin (leaf i).dim) :
    (test leaf).bit (coord leaf i a) = (leaf i).bit a := by
  let e := OwfCommit.OpeningMixture.coords leaf
  change (leaf (e (coord leaf i a)).1).bit (e (coord leaf i a)).2 = _
  rw [coordinate]

@[simp] theorem witness_coord (i : ι) (a : Fin (leaf i).dim) :
    (test leaf).witness (coord leaf i a) = (leaf i).witness a := by
  let e := OwfCommit.OpeningMixture.coords leaf
  change (leaf (e (coord leaf i a)).1).witness (e (coord leaf i a)).2 = _
  rw [coordinate]

variable {d : ℕ} (i : ι) (K : Preparation d (leaf i).dim)

/-- Embedding the output is an isometry, so the Kraus rank and the
residual rejection operator remain the ones of the original leaf. -/
def placed : Preparation d (test leaf).dim where
  rank := K.rank
  kraus a := insertion leaf i * K.kraus a
  residual := by
    have gram (a : Fin K.rank) :
        (insertion leaf i * K.kraus a)ᴴ * (insertion leaf i * K.kraus a) = (K.kraus a)ᴴ * K.kraus a := by
      calc
        _ = (K.kraus a)ᴴ * ((insertion leaf i)ᴴ * insertion leaf i) * K.kraus a := by
          simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
        _ = _ := by rw [insertion_gram,Matrix.mul_one]
    simp only [gram]
    exact K.residual

theorem placed_apply (ρ : Operator d) :
    (placed leaf i K).apply ρ = push (insertion leaf i) (K.apply ρ) := by
  change (∑ a, push (insertion leaf i * K.kraus a) ρ) =
    push (insertion leaf i) (∑ a, push (K.kraus a) ρ)
  rw [CHVBranchTransport.embed_sum]
  exact Finset.sum_congr rfl (fun a _ => (CHVBranchTransport.embed_embed _ _ _).symm)

/-- The common test evaluates exactly the score of the occupied leaf,
for either opening-bit measurement choice. -/
theorem score_placed (P : BitProtocol) (n : ℕ) (measureBit : Bool) (ρ : Operator d) :
    scoreOn (test leaf) P n measureBit ((placed leaf i K).apply ρ) =
      scoreOn (leaf i) P n measureBit (K.apply ρ) := by
  rw [placed_apply]
  exact OwfCommit.NPLocalScoreSum.scoreOn_place leaf (fun _ => 0) (fun _ => le_rfl) (by simp)
    P n i measureBit (K.apply ρ)

private theorem select_pull (keep : Fin (test leaf).dim → Prop) [DecidablePred keep] :
    OwfCommit.NPOpeningAttack.Preparation.select keep * insertion leaf i =
      insertion leaf i * OwfCommit.NPOpeningAttack.Preparation.select (fun a => keep (coord leaf i a)) := by
  rw [insertion_eq]
  ext a b : 1
  simp only [OwfCommit.NPOpeningAttack.Preparation.select,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases eq : a = coord leaf i b
  · subst a
    simp [ProverResponseLaw.insert]
  · simp [ProverResponseLaw.insert,eq]

theorem restrict_placed_apply (keep : Fin (test leaf).dim → Prop) [DecidablePred keep] (ρ : Operator d) :
    ((placed leaf i K).restrict keep).apply ρ =
      ((placed leaf i (K.restrict (fun a => keep (coord leaf i a)))).apply ρ) := by
  change (∑ a, push (OwfCommit.NPOpeningAttack.Preparation.select keep *
    (insertion leaf i * K.kraus a)) ρ) = ∑ a,
      push (insertion leaf i * (OwfCommit.NPOpeningAttack.Preparation.select
        (fun b => keep (coord leaf i b)) * K.kraus a)) ρ
  apply Finset.sum_congr rfl
  intro a _
  rw [← Matrix.mul_assoc,select_pull,Matrix.mul_assoc]

/-- The actual transcript guard commutes with embedding, even when a
leaf allows more than one transcript. -/
theorem score_guard_transport (P : BitProtocol) (n : ℕ) (measureBit : Bool) (ρ : Operator d)
    (reached : Transcript) :
    scoreOn (test leaf) P n measureBit
      (((placed leaf i K).restrict (fun a => (test leaf).transcript a = reached)).apply ρ) =
      scoreOn (leaf i) P n measureBit ((K.restrict (fun a => (leaf i).transcript a = reached)).apply ρ) := by
  rw [restrict_placed_apply,score_placed]
  congr 1
  ext a b : 1
  simp only [Preparation.restrict_entry,transcript_coord]

/-- A leaf with one fixed transcript survives its matching guard in
full. A mismatch transfers its entire weight to rejection. -/
theorem score_guarded (P : BitProtocol) (n : ℕ) (measureBit : Bool) (ρ : Operator d)
    (reached fixedTranscript : Transcript) (fixed : ∀ a, (leaf i).transcript a = fixedTranscript) :
    scoreOn (test leaf) P n measureBit
      (((placed leaf i K).restrict (fun a => (test leaf).transcript a = reached)).apply ρ) =
      if fixedTranscript = reached then scoreOn (leaf i) P n measureBit (K.apply ρ) else 0 := by
  rw [score_guard_transport]
  by_cases h : fixedTranscript = reached
  · rw [ite_eq_left h]
    congr 1
    ext a b : 1
    simp only [Preparation.restrict_entry,fixed,h,true_and,ite_true]
  · rw [ite_eq_right h]
    have empty : (K.restrict (fun a => (leaf i).transcript a = reached)).apply ρ = 0 := by
      ext a b : 1
      simp only [Preparation.restrict_entry,fixed,h,false_and,ite_false,Matrix.zero_apply]
    rw [empty,scoreOn,OwfCommit.NPLocalScoreSum.score_zero]

end
end OwfCommit.NPLeafBlocks
