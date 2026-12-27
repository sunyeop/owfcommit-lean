import OwfCommit.Circuits.AdaptiveControl.AdaptivePathLayout

/-! Errors in coherently recorded adaptive calls accumulate in depth. Each
next call may depend on the fine history; the norm bound has no factor for
the number of possible histories. -/
namespace OwfCommit.AdaptivePath.Tree
open ClassicalInteraction Matrix RewindCircuit MatchedKrausError
open scoped Classical Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.SZKApproximateRound.clm_sub from OwfCommit.Simulation.Implementation.ApproximateRound
variable {Ω : Type} {d : ℕ}

def Replacement : Tree Ω d → Type
  | .leaf _ => Unit
  | @step _ _ m _ next => (Fin m → Operator d) × ((i : Fin m) → Replacement (next i))

def replaced : (T : Tree Ω d) → Replacement T → T.Path → Operator d
  | .leaf _, _, _ => 1
  | .step _ next, (L,rest), ⟨i,p⟩ => replaced (next i) (rest i) p * L i

/-- Each local error compares the coherent columns of one call, with a
common outcome encoding. The bound for the continuation is uniform over
outcomes of that call, and may differ at other prefixes. -/
def Close : (T : Tree Ω d) → Replacement T → ℝ → Prop
  | .leaf _, _, ε => 0 ≤ ε
  | .step K next, (L,rest), ε => ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ ε ∧
    ‖columns K‖ ≤ 1 ∧ ‖columns L‖ ≤ 1 ∧ ‖columns K-columns L‖ ≤ a ∧
    ∀ i, Close (next i) (rest i) b

private theorem columns_apply {e m : ℕ} (K : Fin m → Rect d e) (x : OpeningSpace d) (i : Fin e) (s : Fin m) :
    (clm (columns K) x).ofLp (finProdFinEquiv (i,s)) = (clm (K s) x).ofLp i := by
  change (columns K *ᵥ x.ofLp) (finProdFinEquiv (i,s)) = (K s *ᵥ x.ofLp) i
  simp [Matrix.mulVec,dotProduct,columns]

private theorem energy_columns {e m : ℕ} (K L : Fin m → Rect d e) (x y : OpeningSpace d) :
    ‖clm (columns K) x - clm (columns L) y‖^2 =
      ∑ i, ‖clm (K i) x - clm (L i) y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← (finProdFinEquiv (m := e) (n := m)).sum_comp,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  change ‖(clm (columns K) x).ofLp _ - (clm (columns L) y).ofLp _‖^2 = _
  rw [columns_apply,columns_apply]
  rfl

private theorem joint_error {e : ℕ} (A B : Rect d e) (a : ℝ) (approx : ‖A-B‖ ≤ a) (contract : ‖B‖ ≤ 1)
    (x y : OpeningSpace d) : ‖clm A x - clm B y‖ ≤ a*‖x‖ + ‖x-y‖ := by
  have split : clm A x - clm B y = clm (A-B) x + clm B (x-y) := by
    rw [OwfCommit.SZKApproximateRound.clm_sub,_root_.sub_apply,map_sub]
    abel
  rw [split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((A-B).l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right approx (norm_nonneg _))
  · exact (B.l2_opNorm_mulVec _).trans (by simpa using mul_le_mul_of_nonneg_right contract (norm_nonneg (x-y)))

private theorem sum_square {m : ℕ} (f g : Fin m → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : ∑ i, f i ^ 2 ≤ s^2) (hg : ∑ i, g i ^ 2 ≤ t^2) :
    ∑ i, (f i+g i)^2 ≤ (s+t)^2 := by
  have cf := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  have upper := mul_le_mul ((Real.sqrt_le_iff).mpr ⟨hs,hf⟩) ((Real.sqrt_le_iff).mpr ⟨ht,hg⟩)
    (Real.sqrt_nonneg _) hs
  have eq : ∑ i, (f i+g i)^2 = (∑ i, f i^2) + 2*(∑ i, f i*g i) + ∑ i, g i^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith only [cf.trans upper,hf,hg,eq,add_sq s t]

/-- The squared norm of the aggregate path error, including different
starting vectors, obeys the same perturbation estimate as one contraction. -/
theorem path_energy (T : Tree Ω d) (D : T.Replacement) (ε : ℝ) (fit : T.Close D ε)
    (x y : OpeningSpace d) :
    ∑ p : T.Path, ‖clm (T.product p) x - clm (T.replaced D p) y‖^2 ≤ (ε*‖x‖+‖x-y‖)^2 := by
  induction T generalizing ε x y with
  | leaf o =>
    change (∑ _ : Unit, ‖clm (1 : Operator d) x - clm 1 y‖^2) ≤ _
    rw [Fintype.sum_unique]
    have id (v : OpeningSpace d) : clm (1 : Operator d) v = v := by
      apply WithLp.ofLp_injective
      exact Matrix.one_mulVec _
    rw [id,id]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity [show 0 ≤ ε from fit])).mpr
    exact le_add_of_nonneg_left (mul_nonneg fit (norm_nonneg _))
  | @step m K next ih =>
    rcases D with ⟨L,rest⟩
    obtain ⟨a,b,ha,hb,budget,hK,hL,err,hrest⟩ := fit
    let X (i : Fin m) := clm (K i) x
    let Y (i : Fin m) := clm (L i) y
    have mass : ∑ i, ‖X i‖^2 ≤ ‖x‖^2 := by
      have single := energy_columns K K x 0
      simp only [map_zero,sub_zero] at single
      rw [← single]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (((columns K).l2_opNorm_mulVec x).trans (by simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg x)))
    have gap : ∑ i, ‖X i-Y i‖^2 ≤ (a*‖x‖+‖x-y‖)^2 := by
      rw [← energy_columns K L x y]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (joint_error _ _ a err hL x y)
    have scaled : ∑ i, (b*‖X i‖)^2 ≤ (b*‖x‖)^2 := by
      simpa only [mul_pow,← Finset.mul_sum] using mul_le_mul_of_nonneg_left mass (sq_nonneg b)
    have combine := sum_square (fun i => b*‖X i‖) (fun i => ‖X i-Y i‖)
      (mul_nonneg hb (norm_nonneg x)) (show 0 ≤ a*‖x‖+‖x-y‖ by positivity) scaled gap
    change (∑ p : (i : Fin m) × (next i).Path, _) ≤ _
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ i, (b*‖X i‖+‖X i-Y i‖)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [product,replaced,clm_mul,ContinuousLinearMap.comp_apply,X,Y] using ih i (rest i) b (hrest i) (X i) (Y i)
      _ ≤ _ := combine.trans (by
        apply (sq_le_sq₀ (by positivity) (by positivity [show 0 ≤ ε by linarith])).mpr
        linarith only [mul_le_mul_of_nonneg_right budget (norm_nonneg x)])

def selectedReplacement (T : Tree Ω d) (D : T.Replacement) (z : Ω) (p : T.Path) : Operator d :=
  if T.outcome p = z then T.replaced D p else 0

theorem Close.nonneg {T : Tree Ω d} {D : T.Replacement} {ε : ℝ} (fit : T.Close D ε) : 0 ≤ ε := by
  cases T with
  | leaf o => exact fit
  | step K next =>
    rcases D with ⟨L,rest⟩
    obtain ⟨a,b,ha,hb,budget,_⟩ := fit
    exact (add_nonneg ha hb).trans budget

/-- Discarding the nonselected paths can only reduce the norm error. The
address need only be injective; unused rows of the common register are zero. -/
theorem selected_error {w : ℕ} (T : Tree Ω d) (D : T.Replacement) (z : Ω) (addr : T.Path ↪ Fin w)
    (ε : ℝ) (fit : T.Close D ε) :
    ‖columns (padded addr (T.selected z)) - columns (padded addr (T.selectedReplacement D z))‖ ≤ ε := by
  let K := T.selected z
  let L := T.selectedReplacement D z
  change ‖clm (columns (padded addr K) - columns (padded addr L))‖ ≤ ε
  apply ContinuousLinearMap.opNorm_le_bound _ fit.nonneg
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg fit.nonneg (norm_nonneg x))).mp
  rw [OwfCommit.SZKApproximateRound.clm_sub,_root_.sub_apply,energy_columns]
  have erase :
      (∑ i : Fin w, ‖clm (padded addr K i) x - clm (padded addr L i) x‖^2) =
        ∑ p : T.Path, ‖clm (K p) x - clm (L p) x‖^2 := by
    symm
    apply Finset.sum_of_injOn addr addr.injective.injOn
    · intro _ _
      exact Finset.mem_univ _
    · intro i _ missing
      have outside : ¬∃ p, addr p = i := by
        rintro ⟨p,rfl⟩
        exact missing ⟨p,Finset.mem_univ _,rfl⟩
      simp [padded,outside]
    · intro p _
      rw [padded_at,padded_at]
  rw [erase]
  refine (Finset.sum_le_sum (g := fun p => ‖clm (T.product p) x - clm (T.replaced D p) x‖^2) ?_).trans ?_
  · intro p _
    by_cases hit : T.outcome p = z
    · simp [K,L,selected,selectedReplacement,hit]
    · simp [K,L,selected,selectedReplacement,hit]
  · simpa using path_energy T D ε fit x x

/-- Local per-call errors and a final physical alignment error give a
single error bound on the successful columns of the actual round. -/
theorem compiled_error {T : Tree Bool d} (D : T.Replacement) (C : Circuit d)
    (addr : T.Path ↪ Fin C.finish.rank) (ε η : ℝ) (fit : T.Close D ε)
    (physical : ‖columns (padded addr (T.selectedReplacement D true)) - columns (KrausEquality.matchedKraus C)‖ ≤ η) :
    ‖columns (padded addr (T.selected true)) - columns (KrausEquality.matchedKraus C)‖ ≤ ε+η :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (selected_error T D true addr ε fit) physical)

end
end OwfCommit.AdaptivePath.Tree
