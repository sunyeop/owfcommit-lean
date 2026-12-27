import OwfCommit.Simulation.MeasuredRewindError

/-!
# From the matched branch to statistical simulation

The successful forward branch has a subnormalized state. Statistical hiding controls the
balance of the challenge guess. Combining that estimate with the error of the measured
branch gives a bound for the generated rewind.
-/
namespace OwfCommit.MeasuredBranchSimulator

open ClassicalInteraction Filter GuessCircuitCost HamiltonianProtocol Matrix RewindCircuit
open VerifiedSimulation VerifierSimulation MeasuredRewindError SZKApproximateRepeats
open scoped Classical ComplexOrder ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 750000

private theorem view_le_one (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) :
    (ClassicalInteraction.views P n R).traceDistance ≤ 1 := by
  rw [traceDistance_views,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Label P n R))) (fun i _ =>
    abs_sub (probability P R n false i) (probability P R n true i))
  simp only [abs_of_nonneg (probability_nonneg ..),Finset.sum_add_distrib,sum_probability] at h
  linarith

private theorem real_hiding {B : SenderSemantics} {P : BitProtocol} (hide : StatisticallyHiding B.execution P) :
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Negligible (fun n => ENNReal.ofReal (η n)) ∧
      ∀ n R, (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal (η n) := by
  obtain ⟨ε,small,bound⟩ := hide
  let η (n : ℕ) := (min (ε n) 1).toReal
  have val (n : ℕ) : ENNReal.ofReal (η n) = min (ε n) 1 :=
    ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨η,fun _ => ENNReal.toReal_nonneg,negligible_of_eventual_upper_bound small
    (Eventually.of_forall (fun n => (val n).le.trans (min_le_left _ _))),?_⟩
  exact fun n R => (le_min (bound n R) (view_le_one P n R)).trans (val n).ge

private theorem nat_scale {p : ℕ → ℝ≥0∞} (small : Negligible p) (c : ℕ) :
    Negligible (fun n => (c : ℝ≥0∞)*p n) := by
  induction c with
  | zero => exact negligible_of_eventual_upper_bound small (Eventually.of_forall fun n => by simp)
  | succ c ih =>
    apply (ih.add small).congr
    intro n
    change (c : ℝ≥0∞)*p n + p n = (↑(c+1) : ℝ≥0∞)*p n
    push_cast
    ring

variable {A : NativePrograms} (P : BitProtocol) (G : MeasuredSimulator.Generated A)

/-- Run the generated instrument at each round of the chosen protocol. The definition uses
the identity channel on other protocols. -/
def rounds : RoundFamily A := fun V Q n h graph d i =>
  if Q = P then (G.program V ⟨n,h,graph,d,i⟩).instrument (G.valid V _) else SequentialVerifier.identity d

/-- For each verifier and polynomial graph-size bound, one negligible error controls all
true inputs, round indices, reference dimensions, joint states and final effects. The
comparison uses the unconditioned mass of the matched branch. -/
def Measured : Prop :=
  ∀ (V : A.Verifier) (c k : ℕ), ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
    Negligible (fun n => ENNReal.ofReal (e n)) ∧
    ∀ (n : ℕ) (X : TrueInput), X.vertices ≤ c*(n+1)^k → ∀ i : Fin (SequentialSoundness.logSquaredRounds n),
      let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
      ∀ (r : ℕ) (ρ T : Operator (J.d*r)) (pos : ρ.PosSemidef) (tr : ρ.trace = 1),
        T.PosSemidef → (1-T).PosSemidef →
        |(T * jointToOperator ((A.matchedInstrument V P n X.vertices X.graph J.d i).branch true
          (asDensity ρ pos tr).matrix)).trace.re -
          (T * ((G.program V J).circuit (G.valid V J)).matchedOutput ρ).trace.re| ≤ e n

/-- Combine statistical hiding, the permutation sampler bound and the error of the measured
forward branch to bound the simulated rounds. -/
theorem guarantee {B : SenderSemantics} (hide : StatisticallyHiding B.execution P) (measured : Measured P G) :
    Guarantee A A.canonicalDilation (rounds P G) P := by
  obtain ⟨η,hη,smallη,hideAt⟩ := real_hiding hide
  intro V c k
  obtain ⟨e,he,smalle,compare⟩ := measured V c k
  let cap (n : ℕ) : ℝ := Nat.cast ((c*(n+1)^k)^2 : ℕ)
  let rate (n : ℕ) := 8*(cap n * η n + MatrixGuess.samplerError n + e n)
  have cap0 (n : ℕ) : 0 ≤ cap n := by dsimp [cap]; positivity
  refine ⟨rate,?_,?_⟩
  · have major := nat_scale (((nat_scale (negligible_shifted_pow_mul smallη (k*2)) (c^2)).add
      MatrixGuess.samplerError_negligible).add smalle) 8
    refine major.congr fun n => ?_
    change (↑(8 : ℕ) : ℝ≥0∞) * ((↑(c^2) * (↑(n+1)^ (k*2) * ENNReal.ofReal (η n)) +
      ENNReal.ofReal (MatrixGuess.samplerError n)) + ENNReal.ofReal (e n)) = ENNReal.ofReal (rate n)
    dsimp only [rate]
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)),
      ENNReal.ofReal_add (add_nonneg (mul_nonneg (cap0 n) (hη n)) (MatrixGuess.samplerError_nonneg n)) (he n),
      ENNReal.ofReal_add (mul_nonneg (cap0 n) (hη n)) (MatrixGuess.samplerError_nonneg n),
      ENNReal.ofReal_mul (cap0 n)]
    dsimp only [cap]
    rw [ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,mul_pow,← pow_mul]
    push_cast
    ring
  · intro n X hx i
    let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
    let C := A.canonicalDilation.round V P n X.vertices X.graph X.privateDim i
    let D := (G.program V J).circuit (G.valid V J)
    have gap : MatchedGap C D (e n) := by
      intro r ρ T pos tr ht hc
      have same := A.canonicalDilation.matched V P n X.vertices X.graph X.privateDim i r (asDensity ρ pos tr).matrix
      rw [flatten_asDensity] at same
      change |(T * C.matchedOutput ρ).trace.re - (T * D.matchedOutput ρ).trace.re| ≤ _
      rw [show C.matchedOutput ρ = _ from same]
      exact compare n X hx i r ρ T pos tr ht hc
    have bound := roundGap (native_balance A P V n X i (hη n) (hideAt n)) gap
      (by positivity [hη n,MatrixGuess.samplerError_nonneg n]) (he n)
    have edges : (MatrixGuess.entries X.vertices : ℝ) ≤ cap n := by
      have e := (ProtocolCost.edgeOrder_length X.vertices).le.trans ((ProtocolCost.card_edges_le _).trans
        (Nat.pow_le_pow_left hx 2))
      change MatrixGuess.entries X.vertices ≤ (c*(n+1)^k)^2 at e
      exact Nat.cast_le.mpr e
    intro r ρ T pos tr ht hc
    simp only [rounds,ite_true,PhysicalWorkspace.Program.instrument_eq]
    apply (bound r ρ T pos tr ht hc).trans
    have E := mul_le_mul_of_nonneg_right edges (hη n)
    dsimp only [rate]
    linarith only [E,mul_nonneg (cap0 n) (hη n),MatrixGuess.samplerError_nonneg n]

end
end OwfCommit.MeasuredBranchSimulator
