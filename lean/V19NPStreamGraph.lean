import V19NPStreamWire
import V19NPChosenAttack
import V19NPUniformCosts

/-! Evaluate the graph density on the streaming sender's live law.
The test indexed by all histories is used here to evaluate the expectation. -/
namespace OwfCommit.V19NPStreamGraph
open Matrix ClassicalInteraction ArgumentReduction ProverInstruments ProverResponseLaw
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open private OwfCommit.V19NPChosenAttack.forget_mean from V19NPChosenAttack

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) {base : BitProtocol} (n : ℕ) (valid : PublicStop.Rule)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)
local notation "I" => V19NPGenerator.install U gens
local notation "P₀" => valid.protocol base
variable {size : ℕ} (idx : Fin size ≃ (before (V19NPGenerator.install U gens) D A (valid.protocol base) n).support)
  (m : ℕ) (capacity : V19NPResponseRegisters.Capacity idx m) (positive : 0 < m)
local notation "L₀" => V19NPResponseRegisters.length idx m capacity positive
local notation "μ[" e "]" => V19NPStreamWire.selected U D A P₀ n valid gens (Fin.val e)
local notation "value" => V19NPLiveDensity.value valid idx m capacity positive

theorem entry (rounds : 0 < (P₀).rounds n) (e : Fin m) (i j : Fin (L₀).test.dim)
    (different : (L₀).test.bit i ≠ (L₀).test.bit j) :
    V19NPPathMean.mean μ[e] (value e) i j =
      ((V19NPGraphPreparation.atEdge L₀ e).apply (L₀).round.density) i j := by
  rw [V19NPStreamWire.selected_law U D A P₀ n valid gens e.val rounds,
    OwfCommit.V19NPChosenAttack.forget_mean valid idx m capacity positive e]
  exact V19NPLiveDensity.mean_distinct_bits valid idx m capacity positive e i j different

/-- The fair average of the per-slot evaluations recovers every cross-bit
entry of the original graph test. -/
theorem average_entry (rounds : 0 < (P₀).rounds n) (i j : Fin (L₀).test.dim)
    (different : (L₀).test.bit i ≠ (L₀).test.bit j) :
    (∑ e : Fin m, (m : ℝ)⁻¹ • (V19NPPathMean.mean μ[e] (value e))) i j = (L₀).test.state i j := by
  rw [← V19NPGraphPreparation.atEdge_average L₀]
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  exact Finset.sum_congr rfl fun e _ => congrArg (fun z : ℂ => (m : ℝ)⁻¹ • z)
    (entry U D A n valid gens idx m capacity positive rounds e i j different)

variable (P : BitProtocol) (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)

/-- The public-slot sampler and the costed execution agree on all live
outputs and on total rejection mass. -/
theorem metered_law (cost : V19NPUniformCosts.Primitives) (rounds : 0 < P.rounds n) :
    (V19NPUniformCosts.meteredGenerator cost U D A P n gens width valid).map Prod.fst =
      V19NPStreamWire.experiment U A P n valid (V19NPStreamWire.uniformProgram U D A P n gens width)
        (gens A n).initial := by
  rw [V19NPUniformCosts.generator_output,V19NPStreamWire.uniform_law U D A P n valid gens width rounds]

end
end OwfCommit.V19NPStreamGraph
