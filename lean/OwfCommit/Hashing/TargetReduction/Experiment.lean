import OwfCommit.Hashing.TargetReduction.Bound
import OwfCommit.Recording.Coverage.PendingSelection

/-! Convert the finite reduction to the native probability experiment. One padded binary draw selects all the guesses. A failed response stays a failure. -/
namespace OwfCommit.TargetReductionExperiment

open TargetReductionMean TargetReductionBound
open PendingSelection (padded paddedTrial paddedTrial_map paddedTrial_mass)
open scoped ENNReal
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {K C : Type} [Fintype C]

def law (p : K → PMF C) : Law K C where
  w k c := (p k c).toReal
  pos _ _ := ENNReal.toReal_nonneg
  mass k := by
    rw [← ENNReal.toReal_sum (fun i _ => (p k).apply_ne_top i)]
    have h : ∑ i, p k i = 1 := by simpa only [tsum_fintype] using (p k).tsum_coe
    rw [h,ENNReal.toReal_one]

def partialLaw (p : K → PMF (Option C)) : Law K C where
  w k c := (p k (some c)).toReal
  pos _ _ := ENNReal.toReal_nonneg
  mass k := by
    have h := (law p).mass k
    rw [Fintype.sum_option] at h
    exact le_trans (le_add_of_nonneg_left ((law p).pos k none)) h

theorem map_real (p : K → PMF (Option C)) (k : K) (f : Option C → Bool) {A : C → Prop}
    (reject : f none = false) (eq : ∀ c, f (some c) = true ↔ A c) :
    (((p k).map f) true).toReal = (partialLaw p).chance k A := by
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (fun c _ => by split <;> simp [PMF.apply_ne_top])]
  rw [Fintype.sum_option]
  simp only [reject, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,zero_add]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : f (some c) = true
  · simp [partialLaw,h,mark_yes ((eq c).mp h)]
  · simp [partialLaw,h,mark_no (mt (eq c).mpr h)]

variable {v a b J : ℕ} {I : Type} [Fintype K] [Nonempty K] [Fintype I]
    (t : Trial v K (Bits a) (Bits b) I)
    (g : Bits v → Bits v) (s : I ≃ Fin J) (A : K → Bits a → PMF (Option (Bits a)))

def check (k : K) (x : Bits a) : Option (Bits a) → Bool
  | none => false
  | some z => decide (z ≠ x ∧ t.eval k z = t.eval k x)

def test (y : Bits v) : Option (Bits v) → Bool
  | none => false
  | some z => decide (g z = y)

def game : PMF Bool :=
  (PMF.uniformOfFintype (Bits a)).bind fun x =>
    (PMF.uniformOfFintype K).bind fun k => (A k x).map (check t k x)

def query (x : Bits a) (y : Bits v) (i : I) : PMF (Option (Bits v)) :=
  (PMF.uniformOfFintype K).bind fun k =>
    let q := t.edit i y k x
    (A q x).map (Option.map (t.read i q))

def procedure (y : Bits v) : PMF (Option (Bits v)) :=
  (PMF.uniformOfFintype (Bits a)).bind fun x =>
    paddedTrial none (fun j => query t A x y (s.symm j))

def success : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits v)).bind fun u =>
    (procedure t s A (g u)).map (test g (g u))) true

omit [Fintype I] in
theorem game_law :
    (game t A true).toReal = avg (fun x => t.win (partialLaw fun k => A k x) (fun _ z => z) x) := by
  rw [game,uniform_real]
  apply avg_congr
  intro x
  rw [uniform_real]
  apply avg_congr
  intro k
  apply map_real (fun j => A j x) k _ rfl
  intro c
  simp [check,Trial.collides,ne_comm]

omit [Fintype I] in
theorem query_law (x : Bits a) (y : Bits v) (i : I) :
    (((query t A x y i).map (test g y)) true).toReal =
      avg (fun k => t.report g (partialLaw fun j => A j x) (fun _ z => z) x i y k) := by
  rw [query,PMF.map_bind,uniform_real]
  apply avg_congr
  intro k
  rw [PMF.map_comp]
  apply map_real (fun j => A j x) (t.edit i y k x) _ rfl
  intro c
  simp [test]

theorem score_law :
    avg (fun x => t.score g (partialLaw fun j => A j x) (fun _ z => z) x) =
      (padded J : ℝ) * (success t g s A).toReal := by
  simp only [Trial.score,← query_law]
  rw [success,uniform_real,← avg_scale]
  have norm (u : Bits v) :
      avg (fun x => ∑ i, (((query t A x (g u) i).map (test g (g u))) true).toReal) =
      (padded J : ℝ) * (((procedure t s A (g u)).map (test g (g u))) true).toReal := by
    rw [procedure,PMF.map_bind,uniform_real,← avg_scale]
    apply avg_congr
    intro x
    rw [paddedTrial_map,← s.symm.sum_comp,show test g (g u) none = false by rfl]
    exact paddedTrial_mass false true (by decide) _
  simp only [← norm]
  rw [avg_comm]
  apply avg_congr
  intro x
  rw [avg_sum]

theorem bound {e : ℝ} (secure : t.Bound g e) :
    (game t A true).toReal ≤ e + (padded J : ℝ) * (success t g s A).toReal := by
  rw [game_law,← score_law]
  apply le_trans (avg_mono fun x => secure (partialLaw fun j => A j x) (fun _ z => z) x)
  rw [avg_add,avg_const]

end
end OwfCommit.TargetReductionExperiment
