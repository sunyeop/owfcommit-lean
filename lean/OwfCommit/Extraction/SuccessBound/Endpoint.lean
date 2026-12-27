import OwfCommit.Extraction.SuccessBound.Support
import OwfCommit.Extraction.SuccessBound.Comparison

/-! The three terminal comparisons for the selected common sender.
The winning effect and both original-target witness effects are tested
on exactly the same output measurement. -/
namespace OwfCommit.ExtractionBoundEndpoint

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundEvents ExtractionBoundLabels ExtractionBoundDescendants
open CHVRelationGame CHVJointOutput PublicHashKey OperationalPooledCHV
open CHVPhysicalTarget CHVPrefixExecution CHVCommonGame CHVDiscreteCut
open ExtractionBoundMass ExtractionBoundSums ExtractionBoundPaths ExtractionBoundScale
open ExtractionBoundComparison ExtractionBoundVector ExtractionBoundSupport ExtractionBoundGames
open CHVGlobalPadding
attribute [local instance] nodeFintype
open private OwfCommit.CHVPaperEndpoint.q_pos OwfCommit.CHVPaperEndpoint.eta_le from OwfCommit.Extraction.CHV.PaperEndpoint
open private OwfCommit.CHVCommonGame.honestScore OwfCommit.CHVCommonGame.extractionScore
  OwfCommit.CHVCommonGame.extractionScore_eq from OwfCommit.Extraction.CHV.CommonGame
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts)) (i : Fin contexts)

local notation "N₀" => X.recorder.circuit
local notation "P₀" => OperationalPooledCHV.program X c j context
local notation "m₀" => (TreeSourceExtraction.pivots n (D n))
local notation "k₀" => (ThresholdParameters.output n 0)
local notation "q₀" => (TreeSourceExtraction.labelWidth n (D n))
local notation "β₀" => (TreeSourceExtraction.pivots n (D n)-cut.val)
local notation "w₀" => (ThresholdParameters.output n 0 + (TreeSourceExtraction.pivots n (D n)-cut.val))
local notation "rounds₀" => (Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt))

local notation "S₀" => (selectedSender X c j cut)
local notation "ρ₀" => (selectedState X c j cut)
local notation "d₀" => (registerSize (selectedState X c j cut))
local notation "ι₀" => (targetIndex (ThresholdParameters.output n 0) cut)
local notation "M₀" => (terminalOutput X c j cut context i)
local notation "hp₀" => (div_pos params.positive_real (OwfCommit.CHVPaperEndpoint.q_pos normal))
local notation "hu₀" => (OwfCommit.CHVPaperEndpoint.eta_le params.coin params.positive_real params.half_real normal)

def winning (H : Transcript) : Operator d₀ := (M₀ H).coarse (P₀).openingScore

def witnessing (x : Bits q₀) (H : Transcript) : Operator d₀ :=
  (M₀ H).coarse (witnessTest X c j context x)

def selectedTest : Family cut.val w₀ (Operator d₀) := fun τ =>
  test (relation P₀) (label rounds₀ τ) (M₀ (encodeFrom 0 τ)) (encode (P₀).index)

local notation "E₀" => selectedTest X c j cut context i
local notation "W₀" => witnessing X c j cut context i

theorem positive_test (τ : PublicTranscript cut.val w₀) (u v : Bits w₀) :
    (E₀ τ u v).PosSemidef := ExtractionBoundTrace.coarse_pos _ _

theorem honest_test (τ : PublicTranscript cut.val w₀) (σ : Operator d₀)
    (hσ : σ.PosSemidef) :
    (∑ u, ∑ v, score (E₀ τ u v) σ) =
      score (winning X c j cut context i (finish [] τ)) σ := by
  have h := sum_test (relation P₀) (label rounds₀ τ) (M₀ (encodeFrom 0 τ))
    (encode (P₀).index) (label_inj _ _) σ (terminal_zero X c j cut context i τ σ hσ)
  simp only [wins_encode] at h
  exact h

theorem right_test (y : Bits q₀) (τ : PublicTranscript cut.val w₀) (v : Bits w₀)
    (hv : lookup τ v = ι₀ y) (σ : Operator d₀) (hσ : σ.PosSemidef) :
    (∑ u, score (E₀ τ u v) σ) ≤ score (W₀ y (finish [] τ)) σ := by
  have h := test_right (relation P₀) (label rounds₀ τ) (M₀ (encodeFrom 0 τ))
    (encode (P₀).index) (label_inj _ _) v hσ
  have hx : label rounds₀ τ v = y := by rw [label_eq cut, hv, Equiv.symm_apply_apply]
  rw [hx] at h
  exact h

theorem left_test (y : Bits q₀) (τ : PublicTranscript cut.val w₀) (v : Bits w₀)
    (σ : Operator d₀) (hσ : σ.PosSemidef) :
    (∑ u, if lookup τ u = ι₀ y then score (E₀ τ u v) σ else 0) ≤
      score (W₀ y (finish [] τ)) σ := by
  have h := test_left (relation P₀) (label rounds₀ τ) (M₀ (encodeFrom 0 τ))
    (encode (P₀).index) (label_inj _ _) v y hσ
  have hx (u : Bits w₀) : label rounds₀ τ u = y ↔ lookup τ u = ι₀ y := by
    rw [label_eq cut,Equiv.symm_apply_eq]
  simp only [hx] at h
  exact h

theorem pair_total (A : Paths cut.val w₀ → Operator d₀) (pos : ∀ ω, (A ω).PosSemidef)
    {B : ℝ} (mass : (∑ ω, (A ω).trace.re) ≤ B) :
    (∑ ω, score (along (E₀) ω) (A ω)) ≤ B * (1/(2:ℝ)^β₀) := by
  let x (ω : Paths cut.val w₀) := label rounds₀ ω.1 ω.2.1
  let y (ω : Paths cut.val w₀) := label rounds₀ ω.1 ω.2.2
  have h := recorded_pair_bound (Ω := Paths cut.val w₀) X c j cut context
    (fun _ => i) (fun ω => encodeFrom 0 ω.1) x y A pos mass
    (fun ω a => hit (relation P₀) (x ω) (y ω) (encode (P₀).index a))
    (fun ω a ok => ⟨(hit_info (relation P₀) ok).1,(Bool.and_eq_true _ _ |>.mp ok).2⟩)
  exact h

theorem double_total (z : Fin cut.val) (s : ℕ) (hs : s < z.val) :
    total (fun τ u v => score (E₀ τ u v)
      (push (doublePath S₀ (noise q₀) hp₀ hu₀ [] τ u v s z.val) (ρ₀).density)) ≤
      4 * (zeta q₀ ^ s)^2 * (1/(2:ℝ)^β₀) := by
  let A (ω : Paths cut.val w₀) :=
    push (doublePath S₀ (noise q₀) hp₀ hu₀ [] ω.1 ω.2.1 ω.2.2 s z.val) (ρ₀).density
  have hmass : ∑ ω, (A ω).trace.re ≤ 4 * (zeta q₀ ^ s)^2 := by
    rw [sum_paths]
    exact trace_total (q := q₀) S₀ hp₀ hu₀ ρ₀ w₀ z s hs
  have h := pair_total X c j cut context i A (fun _ => push_pos _ (ρ₀).positive) hmass
  rw [sum_paths] at h
  exact h

theorem average_eq (s : Fin (cut.val+1)) :
    average (q := q₀) (k := w₀) (r := cut.val) S₀ hp₀ hu₀ ι₀ ρ₀ (W₀) s =
      ∑ y : Bits q₀, ((PMF.uniformOfFintype (Bits q₀)) y).toReal *
        witnessScore X c j context params.coin params.positive_real params.half_real cut s i y := by
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  exact (OwfCommit.CHVCommonGame.extractionScore_eq X c j cut context params.coin
    params.positive_real params.half_real s i y).trans
    (selectedWitnessScore_eq X c j cut context params.coin params.positive_real params.half_real s i y)

theorem conditional_triangle :
    Triangle q₀ β₀ (OwfCommit.CHVCommonGame.honestScore X c j cut context i)
      (average (q := q₀) (k := w₀) (r := cut.val) S₀ hp₀ hu₀ ι₀ ρ₀ (W₀)) := by
  refine path_triangle S₀ (noise q₀) hp₀ hu₀ [] (E₀) (ρ₀).density
    (positive_test X c j cut context i) (ρ₀).positive ?_ ?_ ?_ ?_
  · have h := ExtractionBoundHonest.honest_total S₀ (noise q₀) hu₀
      (winning X c j cut context i) [] (E₀) (honest_test X c j cut context i) (ρ₀).positive
    rw [normalize q₀ hu₀] at h
    exact h
  · exact normal_total (q := q₀) S₀ hp₀ hu₀ ι₀ ρ₀ (W₀) (E₀) (right_test X c j cut context i)
  · exact single_total (q := q₀) S₀ hp₀ hu₀ ι₀ ρ₀ (W₀) (E₀) (left_test X c j cut context i)
  · exact double_total X c j cut context i

/-- A single public context suffices for the native lower bound. -/
theorem pure_triangle :
    Triangle q₀ β₀ (honestProbability X c j cut (PMF.pure (0 : Fin 1)))
      (branchScore X c j (PMF.pure (0 : Fin 1)) cut) := by
  have bound := conditional_triangle X c j cut (PMF.pure (0 : Fin 1)) 0
  have hp : branchScore X c j (PMF.pure (0 : Fin 1)) cut =
      average (q := q₀) (k := w₀) (r := cut.val) S₀ hp₀ hu₀ ι₀ ρ₀
        (witnessing X c j cut (PMF.pure (0 : Fin 1)) 0) := by
    funext s
    rw [branchScore,average_eq X c j cut (PMF.pure (0 : Fin 1)) 0 s]
    simp
  rw [hp,honestProbability,Fintype.sum_unique]
  simpa using bound

theorem branch : BranchTriangle (I := I) (f := f) := by
  intro n h sign k b X a c j m q cut ctx _
  have htail : m - cut.val = tail m n a params.cutoff :=
    Nat.sub_sub_self (min_le_left _ _)
  rw [← htail]
  exact pure_triangle X c j cut

/-- Explicit parameters for the full native lower bound at every cut. -/
theorem lower : CHVIdealBound.LowerBound (I := I) (f := f) params ExtractionBoundScale.factor :=
  native_lower_bound branch

theorem bound :
    ∃ (cfg : Parameters) (δ : ℝ), 0 < δ ∧ CHVIdealBound.LowerBound (I := I) (f := f) cfg δ :=
  ExtractionBoundGames.ideal branch

end
end OwfCommit.ExtractionBoundEndpoint
