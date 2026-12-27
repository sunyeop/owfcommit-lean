import OwfCommit.Circuits.Uniform.StandardNormalize

/-!
# Circuits that always return n measured bits

No abort symbol appears in this success experiment. Rerouting puts
every candidate on wires 1 through n. Dropping the success flag can
only increase the probability of returning a valid preimage.
-/
namespace OwfCommit.CircuitStandard

open UniformInverter (Readout)
open FiniteGateSet (basis)
open CircuitBasis.Normalize (standard)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {d : ℕ → ℕ} (f : FunctionFamily d)

def candidate (n q : ℕ) (h : n+1 ≤ q) (j : Fin (2^q)) : Bits n :=
  fun i => (basis q).symm j ⟨1+i.val,by omega⟩

namespace Circuit
variable (A : Circuit d) (fit : ∀ n, n+1 ≤ A.data n)

def answers (n : ℕ) (y : Bits (d n)) : PMF (Bits n) :=
  (A.measure n y).map (candidate n (A.data n) (fit n))

def success (n : ℕ) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (Bits n)).bind fun x =>
    (A.answers fit n (f n x)).map (fun z => decide (f n z = f n x))) true

theorem success_eq :
    A.success f fit =
      inversionProbability f (fun n y => (A.answers fit n y).map some) := by
  funext n
  simp only [success,inversionProbability,PMF.map_comp,Function.comp_def]

private theorem valid (n q : ℕ) (h : n+1 ≤ q) (j : Fin (2^q)) :
    standard.read n q j = if (basis q).symm j ⟨0,by omega⟩ then
        some (candidate n q h j) else none := by
  have ok : standard.Fits n q := by
    unfold Readout.Fits standard
    dsimp only
    omega
  rw [Readout.read,dite_eq_left ok]
  rfl

theorem success_le (port : A.readout = ⟨0,1⟩) (n : ℕ) :
    inversionProbability f A.run n ≤ A.success f fit n := by
  change A.readout = standard at port
  simp only [success,inversionProbability,PMF.bind_apply,tsum_fintype]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [run_eq,port,answers,PMF.map_comp,PMF.map_comp,PMF.map_apply,PMF.map_apply]
  apply ENNReal.tsum_le_tsum
  intro j
  simp only [Function.comp_apply,valid n (A.data n) (fit n)]
  have enough := fit n
  by_cases flag : (basis (A.data n)).symm j ⟨0,by omega⟩ = true <;> simp [flag]

end Circuit

def Hard (f : FunctionFamily d) : Prop :=
  ∀ (A : Circuit d) (fit : ∀ n, n+1 ≤ A.data n), Negligible (A.success f fit)

theorem Hard.oneWay {f : FunctionFamily d} (h : Hard f) : OneWay f := by
  refine (normalized_oneWay_iff f).mpr (fun A port fit => ?_)
  exact Asymptotics.SuperpolynomialDecay.trans_eventuallyLE (Filter.Eventually.of_forall fun _ => zero_le)
    (Asymptotics.superpolynomialDecay_zero _ _) (h A fit) (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall (A.success_le f fit port))

end
end OwfCommit.CircuitStandard
