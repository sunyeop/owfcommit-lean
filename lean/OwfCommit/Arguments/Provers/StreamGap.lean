import OwfCommit.Arguments.Provers.StreamMixture
import OwfCommit.Arguments.Provers.OffDiagonal

/-! Evaluate the signed binding gap directly on the compact streaming
circuit, allowing any common terminal test and classical frame controller. -/
namespace OwfCommit.NPStreamGap
open Matrix ClassicalInteraction ArgumentReduction ProverInstruments NativeSenderOpening NPOpeningAttack
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open private OwfCommit.NPOffDiagonal.installed_signedGap OwfCommit.NPOffDiagonal.branch_entry
  OwfCommit.NPOffDiagonal.branchCross from OwfCommit.Arguments.Provers.OffDiagonal

variable (S : OpeningTest) (P : BitProtocol) (n : ℕ)

def cross (ρ : Operator S.dim) : Operator S.dim := fun i j =>
  if P.verify n (S.transcript i) (S.bit i) (S.witness i) = true ∧
    P.verify n (S.transcript j) (S.bit j) (S.witness j) = true ∧ S.bit i ≠ S.bit j then ρ i j else 0

def gap (ρ : Operator S.dim) : ℝ := (S.effect * cross S P n ρ).trace.re

theorem gap_sum {T : Type} [Fintype T] (r : ℝ) (ρ : T → Operator S.dim) :
    gap S P n (r • ∑ e, ρ e) = r * ∑ e, gap S P n (ρ e) := by
  have linear : cross S P n (r • ∑ e, ρ e) = r • ∑ e, cross S P n (ρ e) := by
    ext i j : 1
    simp only [cross,Matrix.smul_apply,Matrix.sum_apply]
    split <;> simp_all
  simp only [gap,linear,Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum,
    Complex.smul_re,Complex.re_sum,smul_eq_mul]

theorem installed (B : Circuit) (finish : Transcript → B.Control → Preparation B.memory S.dim)
    (live : Transcript → Bool) :
    (test (install B S (restrictToTranscript B S finish)) P n live).signedGap P n =
      gap S P n (preparedDensity B S (restrictToTranscript B S finish) P n live) := by
  rw [OwfCommit.NPOffDiagonal.installed_signedGap]
  apply congrArg (fun X : Operator S.dim => (S.effect * X).trace.re)
  ext i j : 1
  simp only [cross,preparedDensity,Matrix.sum_apply,Matrix.smul_apply,OwfCommit.NPOffDiagonal.branch_entry]
  split <;> simp_all

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (valid : PublicStop.Rule)
  (finish : Transcript → Option (NPStreamSource.Frame (U.Control A n)) → Preparation (gens A n).memory S.dim)
local notation "count" => NPGenerator.slots U gens D width A n
local notation "B" => NPStreamWire.circuit U D A P n gens
local notation "U₀" => NPStreamWire.uniformCircuit U D A P n gens width

/-- The single-register sender's binding gap is the average of the
fixed-slot senders' actual binding gaps. -/
theorem uniform (positive : 0 < P.rounds n) :
    (test (NPStreamMixture.guardedCircuit U D A P n gens width S finish) P n (valid.valid n)).signedGap P n =
      (count : ℝ)⁻¹ * ∑ e : Fin count,
        (test (install ((B) e.val) S (restrictToTranscript ((B) e.val) S finish)) P n (valid.valid n)).signedGap P n := by
  change (test (install U₀ S (restrictToTranscript U₀ S finish)) P n (valid.valid n)).signedGap P n = _
  rw [installed, NPStreamMixture.guardedPreparedDensity_uniform U D A P n gens width valid S finish positive,
    gap_sum]
  simp_rw [installed]

end
end OwfCommit.NPStreamGap
