import OwfCommit.Machines.TapeSimulation.Clock
import OwfCommit.Commitment.HidingBound

/-! Fair sampling with unknown logical length. Every logical tape
has a physical extension of probability at least inverse polynomial.
Extra outputs on other tapes or on timeouts can only raise an event's
probability when the event excludes abort. -/
namespace OwfCommit.TapeSimulationSampling

open FairTapeMachine PooledInverterSynthesis PaddedFairTape
open private OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.constant OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.pow from OwfCommit.Trees.HonestTapeCost
open UniformInverter TapeSimulationWidth UniformWordMachine
open TapeSimulationRun (marked)
open Filter Asymptotics
open scoped ENNReal Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem limit {X Y : Type} [Fintype X] (μ : PMF X) (K : X → PMF Y)
    (y : Y) (b : ℝ≥0∞) (h : ∀ x, K x y ≤ b) : (μ.bind K) y ≤ b := by
  rw [PMF.bind_apply,tsum_fintype]
  have norm : ∑ x, μ x = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional X),μ.tsum_coe]
  calc
    _ ≤ ∑ x, μ x * b := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) zero_le
    _ = _ := by rw [← Finset.sum_mul,norm,one_mul]

theorem particular {X Y : Type} [Fintype X] [Nonempty X] (K : X → PMF Y) (x : X) (y : Y) :
    K x y ≤ (Fintype.card X : ℝ≥0∞) * ((PMF.uniformOfFintype X).bind K) y := by
  let μ := PMF.uniformOfFintype X
  have h : μ x * K x y ≤ (μ.bind K) y := by
    rw [PMF.bind_apply,tsum_fintype]
    exact Finset.single_le_sum (f := fun a => μ a * K a y) (fun _ _ => zero_le) (Finset.mem_univ x)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (Fintype.card X : ℝ≥0∞) from zero_le)
  rw [← mul_assoc,show μ x = (Fintype.card X : ℝ≥0∞)⁻¹ from PMF.uniformOfFintype_apply x,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),one_mul] at h'
  exact h'

theorem bind_scaled {X Y : Type} [Fintype X] (μ : PMF X) (K L : X → PMF Y)
    (y : Y) (b : ℝ≥0∞) (h : ∀ x, K x y ≤ b * L x y) :
    (μ.bind K) y ≤ b * (μ.bind L) y := by
  rw [PMF.bind_apply,PMF.bind_apply,tsum_fintype,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x) zero_le

variable {d w : ℕ → ℕ} (C : Cover (fun n => 2^w n)) (hd : Polynomial d)
  (Q : QuantumCode (fun n => d n + w n))

def logical : InverterLaw d := fun n y =>
  (PMF.uniformOfFintype (Bits (w n))).bind fun t => Q.execute n (append y t)

def machine : Code backend d :=
  .fair hd (length_poly C) (TapeSimulationWidth.physical C) (.call (TapeSimulationClock.compiled C hd Q))

theorem event_bound (n : ℕ) (y : Bits (d n)) (test : Option (Bits n) → Bool) (no : test none = false) :
    ((logical Q n y).map test) true ≤ (↑(2^TapeSimulationWidth.length C n : ℕ) : ℝ≥0∞) *
      (((machine C hd Q).run n y).map test) true := by
  rw [machine,Code.run_fair,logical,PMF.map_bind,PMF.map_bind]
  apply limit
  intro t
  rcases TapeSimulationClock.on_extension C hd Q n y t with abort | yes
  · rw [abort,PMF.pure_map,no]
    simp
  · rw [← yes]
    have h := particular (fun t' => ((TapeSimulationClock.compiled C hd Q).execute n (append y t')).map test)
      (TapeSimulationClock.extend t (room C n)) true
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
    exact h

theorem comparison (f : FunctionFamily d) (n : ℕ) :
    inversionProbability f (logical Q) n ≤ (↑(2^TapeSimulationWidth.length C n : ℕ) : ℝ≥0∞) *
      inversionProbability f (machine C hd Q).run n := by
  unfold inversionProbability
  apply bind_scaled
  intro x
  exact event_bound C hd Q n (f n x) _ rfl

theorem poly_loss {p q : ℕ → ℝ≥0∞} {s : ℕ → ℕ} (poly : Polynomial s)
    (small : Negligible p) (le : ∀ n, q n ≤ (s n : ℝ≥0∞) * p n) :
    Negligible q := by
  obtain ⟨c,k,b⟩ := poly
  refine SuperpolynomialDecay.trans_eventuallyLE (Eventually.of_forall fun _ => zero_le)
    (superpolynomialDecay_zero _ _) (negligible_shifted_pow_mul small (k+1))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop c] with n hn
  apply (le n).trans
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have h := (b n).trans (Nat.mul_le_mul_right _ (show c ≤ n+1 by omega))
  rw [Nat.mul_comm,← pow_succ] at h
  exact_mod_cast h

theorem secure {f : FunctionFamily d} (hf : IsPostQuantumOWF (original backend d) f)
    (tiny : Small w) : Negligible (inversionProbability f (logical Q)) := by
  obtain ⟨A⟩ := cover_iff.mpr tiny
  exact poly_loss (small A) (hf.oneWay (machine A hf.outputLength Q))
    (comparison A hf.outputLength Q f)

end

end OwfCommit.TapeSimulationSampling
