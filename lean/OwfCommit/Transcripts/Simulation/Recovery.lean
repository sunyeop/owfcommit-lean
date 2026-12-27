import OwfCommit.Transcripts.Simulation.Readout

/-!
# When a readout of retained memory recovers an external log

The condition refers only to diagonal probabilities on the real arm.
It implies an equality of complete joint operators. It imposes no
classicality or support hypothesis on the simulated arm.
-/
namespace OwfCommit.TranscriptBridge
open Matrix ClassicalInteraction OutputChannel CompiledViews
open scoped ComplexOrder ENNReal
noncomputable section
set_option maxHeartbeats 500000

variable {d m r : ℕ}

/-- A basis measurement of private memory predicts the separate record
with zero weight on each inconsistent outcome. -/
def Decodes (label : Fin d → Fin m) (σ : JointOperator (d*m) r) : Prop :=
  ∀ i a u, a ≠ label i →
    σ (finProdFinEquiv (i,a),u) (finProdFinEquiv (i,a),u) = 0

private theorem vanishes {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (pos : σ.PosSemidef) {i : ι} (h : σ i i = 0) (j : ι) :
    σ j i = 0 ∧ σ i j = 0 := by
  have star_single : star (Pi.single i (1 : ℂ) : ι → ℂ) = Pi.single i 1 := by
    funext k
    by_cases e : k = i
    · subst k
      simp
    · simp [Pi.single_eq_of_ne e]
  have quad : star (Pi.single i (1 : ℂ)) ⬝ᵥ σ *ᵥ Pi.single i 1 = 0 := by
    rw [star_single, Matrix.mulVec_single_one, single_one_dotProduct]
    exact h
  have col := pos.dotProduct_mulVec_zero_iff.mp quad
  rw [Matrix.mulVec_single_one] at col
  have e : σ j i = 0 := congrFun col j
  have herm : star (σ j i) = σ i j := congrArg (fun M : Matrix ι ι ℂ => M i j) pos.1.eq
  exact ⟨e,herm.symm.trans (by rw [e,star_zero])⟩

/-- A classical record can be reconstructed with the specified
computational-basis readout exactly when it has no inconsistent
diagonal outcome. The reference basis indices need not coincide. -/
theorem recovery_iff (label : Fin d → Fin m) (σ : JointOperator (d*m) r)
    (pos : σ.PosSemidef) (cq : ClassicalLog σ) :
    Decodes label σ ↔
      (withReference (RetainedView.record label) r).apply (jointToOperator (forget σ)) =
        jointToOperator σ := by
  constructor
  · intro predicted
    ext x y : 1
    obtain ⟨⟨x,u⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨y,v⟩,rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
    rw [RetainedView.record_entry]
    simp only [jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    by_cases ha : a = label i
    · by_cases hb : b = label j
      · by_cases e : a = b
        · cases e
          rw [ite_eq_left ⟨ha,hb,rfl⟩,forget,Matrix.sum_apply,
            Finset.sum_eq_single_of_mem a (Finset.mem_univ _),sector_entry]
          intro c _ ne
          rw [sector_entry]
          exact (vanishes pos (predicted i c u (ne.trans_eq ha)) _).2
        · rw [ite_eq_right (fun h => e h.2.2),← sector_entry a b σ i j u v,cq a b e]
          rfl
      · rw [ite_eq_right (fun h => hb h.2.1)]
        exact (vanishes pos (predicted j b v hb) _).1.symm
    · rw [ite_eq_right (fun h => ha h.1)]
      exact (vanishes pos (predicted i a u ha) _).2.symm
  · intro recovers i a u ne
    let x := finProdFinEquiv (finProdFinEquiv (i,a),u)
    have diag := congrArg (fun M : Operator ((d*m)*r) => M x x) recovers.symm
    dsimp only [x] at diag
    rw [RetainedView.record_entry,ite_eq_right (fun h => ne h.1)] at diag
    simpa only [jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply] using diag

/-- An erased bit cannot in general be recovered from a marginal,
even by an arbitrary deterministic map on density matrices. -/
theorem erased_bit {ρ : JointOperator d r} (normalized : ρ.trace = 1) :
    ¬ ∃ reconstruct : JointOperator d r → JointOperator (d*2) r,
      ∀ b : Fin 2, reconstruct (forget (attach b ρ)) = attach b ρ := by
  rintro ⟨reconstruct,h⟩
  simp only [forget_attach] at h
  have e := congrArg (sector (0 : Fin 2) 0) ((h 0).symm.trans (h 1))
  have z : ρ = 0 := by simpa [sector_attach] using e
  rw [z, Matrix.trace_zero] at normalized
  exact zero_ne_one normalized

end
end OwfCommit.TranscriptBridge
