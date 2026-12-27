import OwfCommit.Extraction.SuccessBound.Norms

/-! Forward trace accounting on unnormalized mixed inputs. Completeness
is used before discarding any abort outcome of a physical instrument. -/
namespace OwfCommit.ExtractionBoundMass

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open CHVPublicSchedule
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

def push (A ρ : Operator d) : Operator d := A * ρ * Aᴴ

def score (E ρ : Operator d) : ℝ := (E * ρ).trace.re

theorem push_pos (A : Operator d) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    (push A ρ).PosSemidef := hρ.mul_mul_conjTranspose_same A

@[simp] theorem push_one (ρ : Operator d) : push 1 ρ = ρ := by simp [push]

theorem push_mul (A B ρ : Operator d) : push (A*B) ρ = push A (push B ρ) := by
  simp only [push, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem push_scale {s : ℝ} (hs : 0 ≤ s) (A ρ : Operator d) :
    push (Real.sqrt s • A) ρ = s • push A ρ := by
  rw [push,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← pow_two,Real.sq_sqrt hs]
  rfl

@[simp] theorem score_zero (ρ : Operator d) : score 0 ρ = 0 := by simp [score]
@[simp] theorem score_one (ρ : Operator d) : score 1 ρ = ρ.trace.re := by simp [score]

theorem score_pb (A E ρ : Operator d) : score (pullback A E) ρ = score E (push A ρ) :=
  congrArg Complex.re (pullback_trace A E ρ)

theorem score_sum {Ω : Type} [Fintype Ω] (E : Ω → Operator d) (ρ : Operator d) :
    score (∑ ω, E ω) ρ = ∑ ω, score (E ω) ρ := by
  simp only [score,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]

theorem score_smul (s : ℝ) (E ρ : Operator d) : score (s • E) ρ = s * score E ρ := by
  simp only [score,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem score_scale (s : ℝ) (E ρ : Operator d) : score E (s • ρ) = s * score E ρ := by
  simp only [score,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem trace_scale (s : ℝ) (ρ : Operator d) : (s • ρ).trace.re = s * ρ.trace.re := by
  simpa only [score_one] using score_scale s 1 ρ

theorem trace_pos {ρ : Operator d} (hρ : ρ.PosSemidef) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.mp hρ.trace_nonneg).1

theorem score_pos {E ρ : Operator d} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ score E ρ := by
  have h : (CFC.sqrt E)ᴴ = CFC.sqrt E := (CFC.sqrt_nonneg E).posSemidef.1
  have ht := trace_pos (push_pos (CFC.sqrt E) hρ)
  rw [push,Matrix.trace_mul_cycle,h,CFC.sqrt_mul_sqrt_self _ hE.nonneg] at ht
  exact ht

theorem instrument_mass {Ω : Type} [Fintype Ω] (M : Instrument Ω d) (ρ : Operator d) :
    ∑ o, ∑ i, (push (M.kraus o i) ρ).trace.re = ρ.trace.re := by
  have gram (K : Operator d) : (push K ρ).trace.re = score (Kᴴ * K) ρ :=
    congrArg Complex.re (Matrix.trace_mul_cycle K ρ Kᴴ)
  simp_rw [gram,← score_sum]
  rw [M.complete,score_one]

theorem restricted_mass {Ω A : Type} [Fintype Ω] [Fintype A]
    (M : Instrument Ω d) (f : A → Ω) (hf : Function.Injective f)
    (idx : ∀ a, Fin (M.rank (f a))) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    ∑ a, (push (M.kraus (f a) (idx a)) ρ).trace.re ≤ ρ.trace.re := by
  rw [← instrument_mass M ρ]
  refine Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _) ?_ ?_
  · intro a _
    exact Finset.single_le_sum (f := fun j => (push (M.kraus (f a) j) ρ).trace.re)
      (fun i _ => trace_pos (push_pos _ hρ)) (Finset.mem_univ (idx a))
  · intro a _ _
    exact Finset.sum_nonneg fun i _ => trace_pos (push_pos _ hρ)

variable (S : Sender d) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) {w : ℕ}

theorem rewind_mass (H : Transcript) (p : ℕ) (y : Bits (w+1))
    {ρ : Operator d} (hρ : ρ.PosSemidef) :
    ∑ h, (push (S.rewind η hp hu H p y h false) ρ).trace.re ≤ ρ.trace.re :=
  restricted_mass (CHVIdealStrategy.rewindInstrument (S.rows H p) η hp hu y)
    (fun h : Bits w => ⟨h,false,xor (CHVIdealStrategy.want y h) false⟩)
    (fun _ _ e => congrArg Sigma.fst e) (fun _ => (0 : Fin 1)) hρ

theorem record_mass (H : Transcript) (p : ℕ) {ρ : Operator d} (hρ : ρ.PosSemidef) :
    ∑ y : Bits (w+1), (push (S.record η hp hu H p (some y)) ρ).trace.re ≤ ρ.trace.re :=
  restricted_mass (CHVIdealStrategy.record (S.rows H p) η hp hu).instrument
    (@some (Bits (w+1))) (fun _ _ h => Option.some.inj h) (fun _ => (0 : Fin 1)) hρ

open private OwfCommit.CHVSetupBound.Sender.effect_none
  OwfCommit.CHVSetupBound.Sender.effect_now OwfCommit.CHVSetupBound.Sender.effect_later
  from OwfCommit.Extraction.CHV.SetupBound

variable {k r : ℕ} (T : Transcript → Operator d) (H : Transcript) (y : Bits (k+(r+1)))
  (ρ : Operator d)

theorem no_record :
    score (S.effect η hp hu k 0 T (r+1) none H y) ρ =
      ∑ h, score (S.effect η hp hu k 0 T r none (advance 0 H y h) (Fin.tail y))
        (push (S.rewind η hp hu H (0+H.length) y h false) ρ) := by
  rw [OwfCommit.CHVSetupBound.Sender.effect_none,Sender.rewindEffect,score_sum]
  simp only [score_pb]

theorem record_now :
    score (S.effect η hp hu k 0 T (r+1) (some 0) H y) ρ =
      ∑ z, score (S.effect η hp hu k 0 T (r+1) none H z)
        (push (S.record η hp hu H (0+H.length) (some z)) ρ) := by
  rw [OwfCommit.CHVSetupBound.Sender.effect_now,Sender.switchEffect,score_sum]
  simp only [score_pb,OwfCommit.CHVSetupBound.Sender.effect_none]
  rfl

theorem record_later (j : Fin r) :
    score (S.effect η hp hu k 0 T (r+1) (some j.succ) H y) ρ =
      ∑ h, score (S.effect η hp hu k 0 T r (some j) (advance 0 H y h) (Fin.tail y))
        (push (S.rewind η hp hu H (0+H.length) y h false) ρ) := by
  rw [OwfCommit.CHVSetupBound.Sender.effect_later,Sender.rewindEffect,score_sum]
  simp only [score_pb]

theorem no_record_mass (x : Bits (k+r)) {σ : Operator d} (hσ : σ.PosSemidef) :
    score (S.effect η hp hu k 0 (fun _ => 1) r none H x) σ ≤ σ.trace.re := by
  induction r generalizing H σ with
  | zero => exact (score_one σ).le
  | succ r ih =>
    rw [no_record]
    exact le_trans (Finset.sum_le_sum fun h _ => ih _ _ (push_pos _ hσ))
      (rewind_mass S η hp hu H _ x hσ)

theorem single_mass (x : Bits (k+r)) (j : Fin r) {σ : Operator d} (hσ : σ.PosSemidef) :
    score (S.effect η hp hu k 0 (fun _ => 1) r (some j) H x) σ ≤ σ.trace.re := by
  induction r generalizing H σ with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [record_now]
      refine le_trans ?_ (record_mass (w := k+r) S η hp hu H (0+H.length) hσ)
      exact Finset.sum_le_sum fun z _ =>
        no_record_mass S η hp hu H (k := k) (r := r+1) z (push_pos _ hσ)
    · rw [record_later]
      refine le_trans ?_ (rewind_mass S η hp hu H (0+H.length) x hσ)
      exact Finset.sum_le_sum fun h _ => ih _ _ i (push_pos _ hσ)

end
end OwfCommit.ExtractionBoundMass
