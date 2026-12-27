import OwfCommit.Extraction.CHV.Inverter

/-! Approximate gate synthesis in the uniform inverter. A uniform machine
may implement an ideal finite circuit to negligible statistical error on
its measured output. The original OWF game still runs the machine on the
original image and averages over an independently drawn input. -/
namespace OwfCommit.ApproximateInverter

open Filter PublicHashKey PublicModelAsymptotic
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HeavyTransfer.bind_toReal from OwfCommit.Extraction.HeavyTransfer
open private OwfCommit.ofReal_inversePower from OwfCommit.Commitment.MainTheorem

variable {d : ℕ → ℕ}

/-- A statistical error bound on all Boolean readouts, including abort. -/
def Close {A : Type} (p q : PMF A) (ε : ℝ) := ∀ test : A → Bool,
  |((p.map test) true).toReal - ((q.map test) true).toReal| ≤ ε

private theorem average {A B : Type} [Fintype A] (μ : PMF A) (f g : A → PMF B)
    (ε : ℝ) (h : ∀ a, Close (f a) (g a) ε) : Close (μ.bind f) (μ.bind g) ε := by
  intro test
  rw [PMF.map_bind,PMF.map_bind]
  rw [OwfCommit.HeavyTransfer.bind_toReal,OwfCommit.HeavyTransfer.bind_toReal,← Finset.sum_sub_distrib]
  have prob : ∑ a, (μ a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),← tsum_fintype
      (L := SummationFilter.unconditional A),μ.tsum_coe,ENNReal.toReal_one]
  calc
    _ ≤ ∑ a, |(μ a).toReal * ((f a).map test true).toReal - (μ a).toReal * ((g a).map test true).toReal| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (μ a).toReal * ε := Finset.sum_le_sum fun a _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h a test) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul,prob,one_mul]

theorem readout {A B : Type} {p q : PMF A} {ε : ℝ} (close : Close p q ε) (read : A → B) :
    Close (p.map read) (q.map read) ε := by
  intro test
  simpa only [PMF.map_comp] using close (test ∘ read)

/-- Randomizing the copy, context, or source seed preserves a common
worst-case error bound on the conditional outputs. -/
theorem bind {A B : Type} [Fintype A] (μ : PMF A) {p q : A → PMF B} {ε : ℝ}
    (close : ∀ a, Close (p a) (q a) ε) : Close (μ.bind p) (μ.bind q) ε :=
  average μ p q ε close

theorem inversion_error (f : FunctionFamily d) (ideal actual : InverterLaw d) (n : ℕ) (ε : ℝ)
    (h : ∀ y, Close (ideal n y) (actual n y) ε) :
    |(inversionProbability f ideal n).toReal - (inversionProbability f actual n).toReal| ≤ ε := by
  let check := fun (x : Bits n) (o : Option (Bits n)) => match o with
    | none => false
    | some z => decide (f n z = f n x)
  have row := average (PMF.uniformOfFintype (Bits n))
    (fun x => (ideal n (f n x)).map (check x)) (fun x => (actual n (f n x)).map (check x))
    ε (fun x => readout (h (f n x)) (check x)) id
  have law (A : InverterLaw d) : inversionProbability f A n =
      ((PMF.uniformOfFintype (Bits n)).bind fun x => (A n (f n x)).map (check x)) true := by
    unfold inversionProbability
    congr 2
  rw [law,law]
  simpa only [PMF.map_id] using row

/-- A single original machine and a single negligible error envelope
work on all challenge images at all sufficiently large lengths. -/
structure Implementation (M : ComputationModel d) (ideal : InverterLaw d) where
  machine : M.UniformQPT
  error : ℕ → ℝ≥0∞
  negligible : Negligible error
  outputs : ∀ᶠ n in atTop, ∀ y, Close (ideal n y) (M.run machine n y) (error n).toReal

theorem Implementation.oneWay {M : ComputationModel d} {f : FunctionFamily d} {ideal : InverterLaw d}
    (S : Implementation M ideal) (hf : IsPostQuantumOWF M f) : Negligible (inversionProbability f ideal) := by
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [S.outputs,eventually_toReal_lt S.negligible (k+1),
    eventually_toReal_lt (hf.oneWay S.machine) (k+1),eventually_ge_atTop 1] with n close small hard hn
  have err := (abs_le.mp (inversion_error f ideal (M.run S.machine) n _ close)).2
  have twice : 2 * inversePower n (k+1) ≤ inversePower n k := by
    let x : ℝ := (↑(n+1) : ℝ)
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ n+1 by omega)
    change 2*(x⁻¹)^(k+1) ≤ (x⁻¹)^k
    have pos : 0 < x := by linarith
    rw [pow_succ,← mul_assoc,← div_eq_mul_inv]
    exact (div_le_iff₀ pos).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (x⁻¹)^k by positivity)])
  have smaller : (inversionProbability f ideal n).toReal < inversePower n k := by linarith
  rw [← OwfCommit.ofReal_inversePower]
  exact (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _)
    ENNReal.ofReal_ne_top).mp (by rwa [ENNReal.toReal_ofReal (inverse_pos n k).le])

def exactRun (M : ComputationModel d) (u : M.UniformQPT) : Implementation M (M.run u) where
  machine := u
  error := 0
  negligible := by
    apply negligible_iff_eventually_lt_inv_pow.mpr
    intro k
    apply Eventually.of_forall
    intro n
    change 0 < (↑(n+1) : ℝ≥0∞)⁻¹ ^ k
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) k
  outputs := Eventually.of_forall fun n y test => by simp

/-- Semantic closure under negligible implementation error. OWF hardness
for this auxiliary model follows from hardness for the original machines. -/
def model (M : ComputationModel d) : ComputationModel d where
  ClassicalP := M.ClassicalP
  eval := M.eval
  UniformQPT := Σ ideal : InverterLaw d, Implementation M ideal
  run := Sigma.fst

theorem owf_iff (M : ComputationModel d) (f : FunctionFamily d) :
    IsPostQuantumOWF (model M) f ↔ IsPostQuantumOWF M f :=
  ⟨fun h => ⟨h.outputLength,h.computable,fun u => h.oneWay ⟨M.run u,exactRun M u⟩⟩,
    fun h => ⟨h.outputLength,h.computable,fun u => u.2.oneWay h⟩⟩

def target {F : NativeTargetHash.Family} {M : ComputationModel d} {f : FunctionFamily d}
    (T : NativeTargetHash.ClassicalTargetReduction F M f) :
    NativeTargetHash.ClassicalTargetReduction F (model M) f where
  Attack := T.Attack
  first := T.first
  second := T.second
  simulate := T.simulate
  simulate_first := T.simulate_first
  simulate_second := T.simulate_second
  invert a k h := by
    obtain ⟨u,e,good⟩ := T.invert a k h
    exact ⟨⟨M.run u,exactRun M u⟩,e,good⟩

end
end OwfCommit.ApproximateInverter
