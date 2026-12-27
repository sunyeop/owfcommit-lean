import OwfCommit.Binding.NativeCompiler
import OwfCommit.Extraction.NativeTrialCoupling

/-! The public variant is sampled before the prefix. The same compiler
    stores it in its prefix record and uses one hash attack. Local source
    recorders and wire alphabets can vary with that public variant. -/
namespace OwfCommit.NativePublicCompiler

open CompilerTarget RecorderArgument NativeRecordingTree
open scoped Classical ENNReal

noncomputable section

variable {n C W : ℕ} {Θ Key : Type} [Fintype Θ] [Fintype Key] {hash : Key → Bits n → Message}

/-- Restrict the prefix sampling of the actual compiler to one context.
    Its prefix and suffix types, stored list, continuation and final test
    are the original ones. -/
abbrev withPrefix (P : Program hash C W) (law : Fin C → PMF (Fin P.prefixes)) : Program hash C W :=
  { P with prefixLaw := law }

variable (P : Program hash C W) (μ : PMF Θ) (law : Θ → Fin C → PMF (Fin P.prefixes))

omit [Fintype Key] in
theorem weight_mixture (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
    (keys : PMF Key) (i : Fin C) (z : P.Path) :
    P.weight keys i z = ∑ θ, (μ θ).toReal * (withPrefix P (law θ)).weight keys i z := by
  rw [Program.weight, mix i, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [Program.weight, withPrefix, ENNReal.toReal_mul, Finset.sum_mul, mul_assoc]
  · intro θ _
    exact ENNReal.mul_ne_top (μ.apply_ne_top θ) ((law θ i).apply_ne_top z.1)

omit [Fintype Key] in
/-- The linear weight is a pre-key classical mixture. The stopped event
    and the two reflected branch states are the same for each prefix row. -/
theorem branchMass_mixture (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
    (keys : PMF Key) (i : Fin C) (z : P.Path) (branch : Bool) :
    (P.block keys i z).branchMass (P.phase i z) branch =
      ∑ θ, (μ θ).toReal * ((withPrefix P (law θ)).block keys i z).branchMass (P.phase i z) branch := by
  rw [P.block_mass, weight_mixture P μ law mix keys i z, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro θ _
  change _ = (μ θ).toReal * ((withPrefix P (law θ)).block keys i z).branchMass
    ((withPrefix P (law θ)).phase i z) branch
  rw [(withPrefix P (law θ)).block_mass, mul_assoc]
  rfl

/-- Total retained transition mass uses the actual finite compiler history
    labels, including weighted-zero aborts and padding. -/
def branchTotal (keys : PMF Key) (branch : Bool) : ℝ :=
  ∑ i, ∑ j, (P.block keys i (P.index j)).branchMass (P.phase i (P.index j)) branch

theorem branchTotal_mixture (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
    (keys : PMF Key) (branch : Bool) :
    branchTotal P keys branch = ∑ θ, (μ θ).toReal * branchTotal (withPrefix P (law θ)) keys branch := by
  let contribution θ (i : Fin C) (j : Fin (Fintype.card P.Path)) :=
    (μ θ).toReal * ((withPrefix P (law θ)).block keys i (P.index j)).branchMass (P.phase i (P.index j)) branch
  calc
    _ = ∑ i, ∑ j, ∑ θ, contribution θ i j := by
      unfold branchTotal
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        branchMass_mixture P μ law mix keys i (P.index j) branch
    _ = ∑ i, ∑ θ, ∑ j, contribution θ i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ θ, ∑ i, ∑ j, contribution θ i j := Finset.sum_comm
    _ = _ := by simp only [contribution, branchTotal, Finset.mul_sum]; rfl

variable {K : Θ → Machines}

def mixedMissing (μ : PMF Θ) (E : ∀ θ, Execution (K θ)) (copies W : ℕ) [NeZero W] : ℝ :=
  ∑ θ, (μ θ).toReal * ((copies : ℝ) * (E θ).missing W)

theorem mixedMissing_factor (μ : PMF Θ) (E : ∀ θ, Execution (K θ)) (copies W : ℕ) [NeZero W] :
    mixedMissing μ E copies W = (copies : ℝ) * ∑ θ, (μ θ).toReal * (E θ).missing W := by
  simp only [mixedMissing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => mul_left_comm _ _ _

variable [NeZero W] {E : ∀ θ, Execution (K θ)} {F : ∀ θ, Family (K θ)}
  {terminal : ∀ θ, Terminal (F θ) (E θ) W}

/-- Each local forced recorder uses its own native observation and tree
    codes. Conditioning affects neither the global hash game nor a local
    success test. A context of zero weight can be omitted. -/
theorem branchTwo_le (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i)) (keys : PMF Key)
    (localRun : ∀ θ, μ θ ≠ 0 → Nonempty (NativeTrialCoupling.Realization (withPrefix P (law θ)) keys (terminal θ))) :
    branchTotal P keys false ≤ mixedMissing μ E C W := by
  rw [branchTotal_mixture P μ law mix]
  unfold mixedMissing
  apply Finset.sum_le_sum
  intro θ _
  by_cases zero : μ θ = 0
  · simp [zero]
  · obtain ⟨R⟩ := localRun θ zero
    exact mul_le_mul_of_nonneg_left R.coupling.bound ENNReal.toReal_nonneg

def Realizations (P : Program hash C W) (μ : PMF Θ) (keys : PMF Key)
    (terminal : ∀ θ, Terminal (F θ) (E θ) W) : Prop :=
  ∃ law : Θ → Fin C → PMF (Fin P.prefixes),
    (∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i)) ∧
      ∀ θ, μ θ ≠ 0 → Nonempty (NativeTrialCoupling.Realization (withPrefix P (law θ)) keys (terminal θ))

end

section Hybrid

variable {Θ : Type} [Fintype Θ] {H : TargetHashGame} {n G C W : ℕ} [Fintype (H.Key n)]
  [NeZero G] [NeZero C] [NeZero W] {A : H.Attack} {gap loss tail : ℝ}
  {P : Program (H.hash n) C W} {K : Θ → Machines} {E : ∀ θ, Execution (K θ)}
  {F : ∀ θ, Family (K θ)} {terminal : ∀ θ, Terminal (F θ) (E θ) W}

/-- One staged hash attack and one hybrid run across the public mixture.
    Only the branch-two estimate is averaged from local recorder runs. -/
noncomputable def hybridBounds (S : Stages H A n C W P) (D : Hybrid (G := G) P gap loss tail) (μ : PMF Θ)
    (law : Θ → Fin C → PMF (Fin P.prefixes)) (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
    (localRun : ∀ θ, μ θ ≠ 0 → Nonempty
      (NativeTrialCoupling.Realization (withPrefix P (law θ)) (H.keygen n) (terminal θ))) :
    CompilerBoundsAt G C W gap ((H.experiment A n) true).toReal (mixedMissing μ E C W) loss tail :=
  CompilerTarget.hybridBounds S D (branchTwo_le P μ law mix (H.keygen n) localRun)

noncomputable def hybridOfRealizations (S : Stages H A n C W P) (D : Hybrid (G := G) P gap loss tail) (μ : PMF Θ)
    (runs : Realizations P μ (H.keygen n) terminal) :
    CompilerBoundsAt G C W gap ((H.experiment A n) true).toReal (mixedMissing μ E C W) loss tail :=
  hybridBounds S D μ runs.choose runs.choose_spec.1 runs.choose_spec.2

end Hybrid

end OwfCommit.NativePublicCompiler
