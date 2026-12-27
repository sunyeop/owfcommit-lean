import OwfCommit.Arguments.Provers.OpeningAttack
import OwfCommit.Arguments.Provers.ResponseRegisters

/-! Apply an opening preparation to the native response state before
averaging. Its input on each path is the residual prover register of
that path. The response isometry keeps all Kraus indices coherent. -/
namespace OwfCommit.NPResponsePreparation
open ClassicalInteraction Matrix ProverInstruments ArgumentReduction ProverResponseLaw ResponseMeasurement
open NPOpeningAttack
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {a d z : ℕ} (K : Preparation d z) (J : Matrix (Fin d) (Fin a) ℂ)

/-- Precompose the trace-decreasing opening operation with a retained
isometry on the current prover state. -/
def afterIsometry (gram : Jᴴ * J = 1) : Preparation a z where
  rank := K.rank
  kraus k := K.kraus k * J
  residual := by
    have eq : 1 - ∑ k, (K.kraus k * J)ᴴ * (K.kraus k * J) =
        Jᴴ * (1 - ∑ k, (K.kraus k)ᴴ * K.kraus k) * J := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,gram,Matrix.mul_sum,Matrix.sum_mul]
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [eq]
    exact K.residual.conjTranspose_mul_mul_same _

theorem afterIsometry_apply (gram : Jᴴ * J = 1) (ρ : Operator a) :
    (afterIsometry K J gram).apply ρ = K.apply (J * ρ * Jᴴ) := by
  simp only [afterIsometry,Preparation.apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem apply_average {ι : Type} [Fintype ι] (w : ι → ℝ) (ρ : ι → Operator d) :
    K.apply (∑ i, (w i : ℂ) • ρ i) = ∑ i, (w i : ℂ) • K.apply (ρ i) := by
  simp only [Preparation.apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [Finset.sum_comm]

open private OwfCommit.ProverResponseLaw.insert_isometry OwfCommit.ProverResponseLaw.Sectors.output_blocks
  OwfCommit.ProverResponseLaw.Sectors.block from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {M : ReductionModel} {R : Relation} {U : Family R} {D : WitnessPreservingReduction M R} {A : U.Program}
  {P : BitProtocol} {n m : ℕ} {Q : Round P n d m} (S : Sectors U D A P n Q)

def fullColumns (i : Fin S.size) :=
  insert (component (S.output false) i) * (response U A P n false (S.index i).val).dilation

theorem fullColumns_gram (i : Fin S.size) : (fullColumns S i)ᴴ * fullColumns S i = 1 := by
  let L := response U A P n false (S.index i).val
  let J := insert (component (S.output false) i)
  change (J * L.dilation)ᴴ * (J * L.dilation) = 1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = L.dilationᴴ * (Jᴴ * J) * L.dilation := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [OwfCommit.ProverResponseLaw.insert_isometry,Matrix.mul_one]; exact InstrumentDilation.embed_isometry _

def localPreparation (i : Fin S.size) := afterIsometry K (fullColumns S i) (fullColumns_gram S i)

/-- Preparing the opening register from the actual unmeasured full
response is the sum of the original preparation paths, with their
original weights and conditional quantum memories. -/
theorem prepare_from_paths : K.apply Q.density =
    ∑ i, (prefixWeight (before U D A P n) S.index i : ℂ) •
      (localPreparation K S i).apply (response U A P n false (S.index i).val).state.density := by
  change K.apply (Q.outputState false) = _
  rw [OwfCommit.ProverResponseLaw.Sectors.output_blocks,apply_average]
  apply Finset.sum_congr rfl
  intro i _
  rw [localPreparation,afterIsometry_apply]
  congr 2
  simp only [OwfCommit.ProverResponseLaw.Sectors.block,Response.outState,fullColumns,Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

end
end OwfCommit.NPResponsePreparation
