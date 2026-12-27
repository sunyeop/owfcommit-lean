import OwfCommit.Circuits.EffectBounds.Basic

/-!
# Composing bounds on acceptance effects

Pulling an output effect back through a program preserves order and respects sequential
composition. The error bounds for successive stages add when the specified continuation
preserves aborts.
-/
namespace OwfCommit.EffectBound

open ClassicalInteraction Matrix ProverInstruments HeavyParentInstrument
open SourceRootReadout RecorderMarginals
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.SourceInstrument.unitReference_injective from OwfCommit.Extraction.SourceInstrument
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput

variable {X Y : Type} {d : ℕ}

theorem pull_trace (S : Program X d) (E : X → Operator d) (ρ : Operator d) :
    (pull S E * ρ).trace =
      ∑ a : S.Path, (E (S.report a) * branchOperator S.instrument a ρ).trace := by
  simp only [pull,branchOperator,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (S.instrument.kraus a i)ᴴ]
  simp only [Matrix.mul_assoc]

theorem pull_continueWith (S : Program X d) (next : X → Program Y d) (E : Y → Operator d) :
    pull (S.continueWith next) E = pull S (fun x => pull (next x) E) := by
  have h (a : S.Path) (b : (next (S.report a)).Path) (ρ : Operator d) :
      branchOperator (S.continueWith next).instrument ⟨a,b⟩ ρ =
        branchOperator (next (S.report a)).instrument b (branchOperator S.instrument a ρ) := by
    apply OwfCommit.SourceInstrument.unitReference_injective
    rw [← unitReference_branch,← unitReference_branch,← unitReference_branch]
    exact keepDependent_branch S.instrument (fun a => (next (S.report a)).instrument)
      (unitReference ρ) a b
  ext i j : 1
  let ρ : Operator d := Matrix.single j i 1
  have tr : (pull (S.continueWith next) E * ρ).trace =
      (pull S (fun x => pull (next x) E) * ρ).trace := by
    rw [pull_trace,pull_trace]
    change (∑ a : Σ t : S.Path, (next (S.report t)).Path,
      (E ((S.continueWith next).report a) * branchOperator (S.continueWith next).instrument a ρ).trace) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pull_trace]
    exact Finset.sum_congr rfl (fun b _ => by rw [h]; rfl)
  simpa [ρ,Matrix.trace_mul_single] using tr

theorem pull_zero (S : Program X d) : pull S (fun _ => 0) = 0 := by
  simp [pull]

theorem pull_one (S : Program X d) : pull S (fun _ => 1) = 1 := by
  simpa only [pull,Matrix.mul_one] using S.instrument.complete

theorem pull_pure_zero (x : X) (E : X → Operator d) (hx : E x = 0) :
    pull (Program.pure x d) E = 0 := by
  unfold pull
  apply Finset.sum_eq_zero
  intro a _
  rw [show E ((Program.pure x d).report a) = 0 from hx]
  simp

theorem pull_sub (S : Program X d) (A B : X → Operator d) :
    pull S (fun x => A x - B x) = pull S A - pull S B := by
  simp only [pull,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem pull_scalar (S : Program X d) (ε : ℝ) :
    pull S (fun _ => ε • (1 : Operator d)) = ε • (1 : Operator d) := by
  simp only [pull, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← Finset.smul_sum, S.instrument.complete]

theorem pull_nonneg (S : Program X d) {E : X → Operator d} (h : ∀ x, 0 ≤ E x) :
    0 ≤ pull S E :=
  (Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun i _ =>
    (h (S.report a)).posSemidef.conjTranspose_mul_mul_same (S.instrument.kraus a i)).nonneg

theorem pull_mono (S : Program X d) {A B : X → Operator d} (h : ∀ x, A x ≤ B x) :
    pull S A ≤ pull S B := by
  rw [← sub_nonneg,← pull_sub]
  exact pull_nonneg S (fun x => sub_nonneg.mpr (h x))

theorem pull_le_one (S : Program X d) {E : X → Operator d} (h : ∀ x, E x ≤ 1) :
    pull S E ≤ 1 :=
  (pull_mono S (B := fun _ => 1) h).trans_eq (pull_one S)

variable {S T : Program (Option X) d} {ε δ : ℝ}

theorem Near.refl (S : Program (Option X) d) (hε : 0 ≤ ε) : Near S S ε := by
  intro _ _ _ _
  rw [sub_self]
  exact (Matrix.PosSemidef.one.smul hε).nonneg

theorem Near.reportMap (h : Near S T ε) (f : Option X → Option Y) (hf : f none = none) :
    Near (OwfCommit.CHVSourceInput.reportMap S f)
      (OwfCommit.CHVSourceInput.reportMap T f) ε := by
  intro E hn hp hu
  exact h (E ∘ f) (by simp [hf,hn]) (fun x => hp (f x)) (fun x => hu (f x))

theorem Near.map (h : Near S T ε) (f : X → Y) :
    Near (OwfCommit.CHVSourceInput.reportMap S (Option.map f))
      (OwfCommit.CHVSourceInput.reportMap T (Option.map f)) ε :=
  h.reportMap (Option.map f) rfl

theorem near_after (P : Program X d) {A B : X → Program (Option Y) d}
    (h : ∀ x, Near (A x) (B x) ε) :
    Near (P.continueWith A) (P.continueWith B) ε := by
  intro E hn hp hu
  rw [pull_continueWith,pull_continueWith, ← pull_sub]
  exact (pull_mono P (B := fun _ => ε • (1 : Operator d))
    (fun x => h x E hn hp hu)).trans_eq (pull_scalar P ε)

theorem Near.continueWith (fst : Near S T ε) {A B : Option X → Program (Option Y) d}
    (abort : A none = Program.pure none d) (snd : ∀ x, Near (A x) (B x) δ) :
    Near (S.continueWith A) (T.continueWith B) (ε+δ) := by
  intro E hn hp hu
  have h := fst (fun x => pull (A x) E) (by rw [abort]; exact pull_pure_zero none E hn)
    (fun x => pull_nonneg (A x) hp) (fun x => pull_le_one (A x) hu)
  rw [← pull_continueWith,← pull_continueWith] at h
  have k := near_after T snd E hn hp hu
  rw [add_smul]
  exact le_trans (le_of_eq (sub_add_sub_cancel _ _ _).symm) (add_le_add h k)

theorem Near.thenSame (fst : Near S T ε) (A : Option X → Program (Option Y) d)
    (abort : A none = Program.pure none d) :
    Near (S.continueWith A) (T.continueWith A) ε := by
  simpa using fst.continueWith abort (fun x => Near.refl (A x) (le_refl (0:ℝ)))

end
end OwfCommit.EffectBound
