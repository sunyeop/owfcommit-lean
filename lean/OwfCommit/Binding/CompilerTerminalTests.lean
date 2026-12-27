import OwfCommit.Binding.CompilerOpeningTests

/-! The final hybrid reads the retained and surviving marked histories with
their original masses. Abort and rejection stay in the same probability law. -/
namespace OwfCommit.CompilerTarget

open scoped Classical InnerProductSpace ENNReal
noncomputable section

namespace OpeningHybrid

/-- Draw the fair coherent-or-measured challenge and report whether the
test guessed it correctly. An accepting test guesses the coherent mode. -/
def guessLaw (test : Bool → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun b => (test b).map fun accept => if b then !accept else accept

theorem probability_guessLaw (test : Bool → PMF Bool) :
    CompilerTarget.probability (guessLaw test) =
      (1 + (CompilerTarget.probability (test false) - CompilerTarget.probability (test true))) / 2 := by
  have read (b : Bool) : ((test b).map (fun accept => if b then !accept else accept)) true =
      if b then test b false else test b true := by
    cases b <;> simp [PMF.map_apply, tsum_fintype]
  let fair := PMF.uniformOfFintype Bool
  have half (b : Bool) : (fair b).toReal = (2 : ℝ)⁻¹ := by
    simp [fair, PMF.uniformOfFintype_apply]
  have total := SourceRepairCost.expectation_const (test true) 1
  simp only [SourceRepairCost.expectation, Fintype.sum_bool, mul_one] at total
  unfold CompilerTarget.probability guessLaw
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, read true, read false]
  change (fair true * test true false + fair false * test false true).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (fair.apply_ne_top true) ((test true).apply_ne_top false))
    (ENNReal.mul_ne_top (fair.apply_ne_top false) ((test false).apply_ne_top true))]
  simp only [ENNReal.toReal_mul, half]
  linarith

/-- The change in actual guessing probability is half the change in the
signed coherent-minus-measured gap. An improvement is a negative loss. -/
theorem guessLaw_difference (before after : Bool → PMF Bool) :
    CompilerTarget.probability (guessLaw before) - CompilerTarget.probability (guessLaw after) =
      ((CompilerTarget.probability (before false) - CompilerTarget.probability (before true)) -
        (CompilerTarget.probability (after false) - CompilerTarget.probability (after true)))/2 := by
  rw [probability_guessLaw, probability_guessLaw]
  ring

/-- The independent fair challenge can be drawn after choosing the public
recorder context, so the actual guessing law keeps the original weights. -/
theorem guessLaw_mixture {Θ : Type*} (μ : PMF Θ) (test : Θ → Bool → PMF Bool) :
    guessLaw (fun b => μ.bind (fun θ => test θ b)) = μ.bind (fun θ => guessLaw (test θ)) := by
  unfold guessLaw
  simp only [PMF.map_bind]
  exact PMF.bind_comm _ _ _

theorem probability_guessLaw_mixture {Θ : Type*} [Fintype Θ] (μ : PMF Θ) (test : Θ → Bool → PMF Bool) :
    CompilerTarget.probability (guessLaw (fun b => μ.bind (fun θ => test θ b))) =
      ∑ θ, (μ θ).toReal * CompilerTarget.probability (guessLaw (test θ)) := by
  rw [guessLaw_mixture, CompilerTarget.probability, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul, CompilerTarget.probability]
  · intro θ _
    exact ENNReal.mul_ne_top (μ.apply_ne_top θ) ((guessLaw (test θ)).apply_ne_top true)

end OpeningHybrid

theorem ReflectedScore.nonneg (h : ReflectedHistory) (b : Bool) : 0 ≤ acceptance h b := by
  cases b <;> simp only [acceptance] <;> positivity

theorem ReflectedScore.le_alpha (h : ReflectedHistory) (b : Bool) : acceptance h b ≤ h.alpha := by
  have contraction (v : OpeningSpace h.dim) : ‖h.accept.starProjection v‖^2 ≤ ‖v‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h.accept.norm_starProjection_apply_le v) 2
  cases b
  · have orthogonal : ⟪h.state false, h.state true⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (h.disjointBits (h.validState true)) _ (h.validState false)
    refine (contraction (h.state false + h.state true)).trans_eq ?_
    rw [norm_add_sq (𝕜 := ℂ), orthogonal]
    simp [ReflectedHistory.alpha]
  · exact add_le_add (contraction _) (contraction _)

namespace TerminalLaw

variable {H : TargetHashGame} {n C W : ℕ} [Fintype (H.Key n)] {P : Program (H.hash n) C W}
    (D : TerminalLaw P)

/-- A padded copy has no stopping branch. -/
def Padding : Prop :=
  ∀ (i : Fin C), D.realCopies ≤ i.val → ∀ x, D.stopped i x = PMF.pure none

private theorem block_zero (pad : D.Padding) (i : Fin C) (hi : D.realCopies ≤ i.val) (z : P.Path) :
    (P.block (H.keygen n) i z).alpha = 0 := by
  by_cases hit : P.hit i z
  · rw [Program.block, ite_eq_left hit, scaled_alpha _ (P.weight_nonneg ..)]
    by_cases pos : 0 < (P.row i z.1 z.2.1 z.2.2).history.alpha
    · have zero : P.weight (H.keygen n) i z = 0 := by
        rw [D.marginal i z hit pos]
        simp [pad i hi]
      simp [zero]
    · rw [le_antisymm (le_of_not_gt pos) (P.row i z.1 z.2.1 z.2.2).history.alpha_nonneg, mul_zero]
  · rw [Program.block, ite_eq_right hit, scaled_alpha _ le_rfl, zero_mul]

private theorem prefix_mass (m : ℕ) :
    (∑ i : Fin m, D.coins.mass i / 2) + D.coins.mass m ≤ 1 := by
  induction m with
  | zero => simpa using D.coins.start
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin m, D.coins.mass i / 2) + D.coins.mass m / 2 + D.coins.mass (m+1) ≤ 1
    linarith [D.coins.fair m]

private theorem hit_mass (pad : D.Padding) :
    (∑ u : Fin C × Fin (Fintype.card P.Path), (P.block (H.keygen n) u.1 (P.index u.2)).alpha) ≤
      ∑ i : Fin D.realCopies, D.coins.mass i / 2 := by
  let embed : Fin D.realCopies ↪ Fin C :=
    ⟨Fin.castLE D.padded, fun _ _ h => Fin.ext (congrArg (fun j : Fin C => j.val) h)⟩
  rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embed)), Finset.sum_map]
  · apply Finset.sum_le_sum
    intro i _
    rw [P.index.sum_comp (fun z => (P.block (H.keygen n) (embed i) z).alpha)]
    exact D.copy_mass (embed i)
  · intro i _ outside
    have hi : D.realCopies ≤ i.val := by
      by_contra! h
      exact outside (Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [D.block_zero pad i hi, Finset.sum_const_zero]

/-- Keep the public label of each surviving no-stop row and each retained
stopping row disjoint. -/
abbrev Row := Fin D.coins.count ⊕ (Fin C × Fin (Fintype.card P.Path))

def rowWeight : D.Row → ℝ
  | .inl x => D.coins.reached D.realCopies x * (D.leftover x).alpha
  | .inr u => (P.block (H.keygen n) u.1 (P.index u.2)).alpha

def rowScore (b : Bool) : D.Row → ℝ
  | .inl x => D.coins.reached D.realCopies x * ReflectedScore.acceptance (D.leftover x) b
  | .inr u => ReflectedScore.acceptance (P.block (H.keygen n) u.1 (P.index u.2)) b

theorem rowScore_nonneg (b : Bool) (row : D.Row) : 0 ≤ D.rowScore b row := by
  cases row
  · exact mul_nonneg (D.coins.reached_nonneg _ _) (ReflectedScore.nonneg _ _)
  · exact ReflectedScore.nonneg _ _

theorem rowScore_le (b : Bool) (row : D.Row) : D.rowScore b row ≤ D.rowWeight row := by
  cases row
  · exact mul_le_mul_of_nonneg_left (ReflectedScore.le_alpha _ _) (D.coins.reached_nonneg _ _)
  · exact ReflectedScore.le_alpha _ _

theorem total_mass (pad : D.Padding) : (∑ row : D.Row, D.rowWeight row) ≤ 1 := by
  rw [Fintype.sum_sum_type]
  have tail : (∑ x : Fin D.coins.count,
      D.coins.reached D.realCopies x * (D.leftover x).alpha) ≤ D.coins.mass D.realCopies := by
    simpa only [CoinProcess.mass, mul_one] using
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (D.normalized x) (D.coins.reached_nonneg _ x))
  calc
    _ ≤ D.coins.mass D.realCopies + ∑ i : Fin D.realCopies, D.coins.mass i / 2 :=
      add_le_add tail (D.hit_mass pad)
    _ ≤ 1 := by rw [add_comm]; exact D.prefix_mass D.realCopies

def outcomeMass (b : Bool) : Option (Bool × D.Row) → ℝ
  | none => 1 - ∑ row, D.rowWeight row
  | some (true,row) => D.rowScore b row
  | some (false,row) => D.rowWeight row - D.rowScore b row

private theorem outcome_nonneg (pad : D.Padding) (b : Bool) (o : Option (Bool × D.Row)) :
    0 ≤ D.outcomeMass b o := by
  rcases o with _ | ⟨success,row⟩
  · exact sub_nonneg.mpr (D.total_mass pad)
  · cases success
    · exact sub_nonneg.mpr (D.rowScore_le b row)
    · exact D.rowScore_nonneg b row

/-- Read the final acceptance instrument on each disjoint public row.
The missing mass is an unconditioned abort outcome. -/
def outcome (pad : D.Padding) (b : Bool) : PMF (Option (Bool × D.Row)) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (D.outcomeMass b o)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => D.outcome_nonneg pad b o), Fintype.sum_option,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [outcomeMass, Finset.sum_sub_distrib, add_sub_cancel, sub_add_cancel, ENNReal.ofReal_one])

/-- Observe the same accepting event as the compiler, forgetting the
public row after the test. -/
def test (pad : D.Padding) (b : Bool) : PMF Bool :=
  (D.outcome pad b).map (fun o => o.any Prod.fst)

theorem test_probability (pad : D.Padding) (b : Bool) :
    probability (D.test pad b) = D.mode b := by
  rw [probability, test, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Option.any_some, Option.any_none, Bool.true_eq_false, ite_false, ite_true,
    Finset.sum_const_zero, zero_add, add_zero, outcome, PMF.ofFintype_apply, outcomeMass]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun row _ => D.rowScore_nonneg b row),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun row _ => D.rowScore_nonneg b row), Fintype.sum_sum_type]
  rfl

/-- Use the reflected test at the terminal index. Only intermediate
recorder tests come from the supplied continuation. -/
def ending (pad : D.Padding) (intermediate : ℕ → Bool → PMF Bool)
    (i : ℕ) (b : Bool) : PMF Bool :=
  if i+1 = C then D.test pad b else intermediate i b

theorem ending_final [NeZero C] (pad : D.Padding) (intermediate : ℕ → Bool → PMF Bool)
    {G : ℕ} [NeZero G] (t : OpeningTest) (proto : BitProtocol)
    (shares : List (Fin t.dim → Bool)) (negate b : Bool) :
    OpeningHybrid.tests (G := G) t proto n shares negate (D.ending pad intermediate) C b =
      D.test pad b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne C)
  simp only [OpeningHybrid.tests, ending, Nat.succ_eq_add_one, ite_true]

end TerminalLaw

/-- The compiler's first and final tests come from the verified opening
experiment and the retained subnormalized rows, respectively. -/
def HybridTests.ofOpeningAndTerminal
    {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)] [NeZero G] [NeZero C]
    {P : Program (H.hash n) C W} {loss tail : ℝ}
    (t : OpeningTest) (proto : BitProtocol) (shares : List (Fin t.dim → Bool)) (fit : shares.length ≤ G)
    (negate : Bool) (D : TerminalLaw P) (pad : D.Padding) (intermediate : ℕ → Bool → PMF Bool)
    (cost : Fin C → ℝ)
    (step : ∀ (i : Fin C) b,
      |probability (OpeningHybrid.tests (G := G) t proto n shares negate (D.ending pad intermediate) i.val b) -
        probability (OpeningHybrid.tests (G := G) t proto n shares negate (D.ending pad intermediate) (i.val+1) b)|
          ≤ cost i)
    (total : (∑ i, cost i) ≤ loss) (tailBudget : (1/2 : ℝ)^D.realCopies / 2 ≤ tail) :
    HybridTests (G := G) P (orient negate (t.shareGapSum proto n shares)) loss tail :=
  HybridTests.ofOpening t proto shares fit negate D (D.ending pad intermediate) 0
    (fun b => by rw [D.ending_final, D.test_probability, zero_add]) cost step total tailBudget

/-- Charge the steps by their signed loss in the actual fair-challenge
guessing game. The same verified initial test and reflected terminal law
are used, even when an intermediate recorder step improves the guess. -/
def HybridTests.ofOpeningAndTerminalSigned
    {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)] [NeZero G] [NeZero C]
    {P : Program (H.hash n) C W} {loss tail : ℝ}
    (t : OpeningTest) (proto : BitProtocol) (shares : List (Fin t.dim → Bool)) (fit : shares.length ≤ G)
    (negate : Bool) (D : TerminalLaw P) (pad : D.Padding) (intermediate : ℕ → Bool → PMF Bool)
    (cost : Fin C → ℝ)
    (step : ∀ i : Fin C,
      let test := OpeningHybrid.tests (G := G) t proto n shares negate (D.ending pad intermediate)
      probability (OpeningHybrid.guessLaw (test i.val)) -
        probability (OpeningHybrid.guessLaw (test (i.val+1))) ≤ cost i)
    (total : (∑ i, cost i) ≤ loss) (tailBudget : (1/2 : ℝ)^D.realCopies / 2 ≤ tail) :
    HybridTests (G := G) P (orient negate (t.shareGapSum proto n shares)) loss tail where
  terminal := D
  shareTest := OpeningHybrid.paddedShare t proto n shares negate
  test := OpeningHybrid.tests t proto n shares negate (D.ending pad intermediate)
  shares := (OpeningHybrid.padded_sum t proto n shares negate fit).symm
  initial _ := rfl
  reject := 0
  finalTest b := by rw [D.ending_final, D.test_probability, zero_add]
  repairBudget := by
    refine (Finset.sum_le_sum (g := cost) fun i _ => ?_).trans total
    have h := step i
    dsimp only at h
    rw [OpeningHybrid.guessLaw_difference] at h
    exact h
  tailBudget := tailBudget

theorem HybridTests.guess_probability {H : TargetHashGame} {n G C W : ℕ}
    [Fintype (H.Key n)] [NeZero G] {P : Program (H.hash n) C W} {gap loss tail : ℝ}
    (D : HybridTests (G := G) P gap loss tail) (i : ℕ) :
    probability (OpeningHybrid.guessLaw (D.test i)) = D.guess i :=
  OpeningHybrid.probability_guessLaw (D.test i)

end
end OwfCommit.CompilerTarget
