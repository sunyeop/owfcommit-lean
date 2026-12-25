import V19GaugeProofAlign
import V19FreshProofDual
import V19MotionProofPull
import V19EndLiftProofLayout
import V19RootEstimatorSector

/-! A coordinate read prepares a fixed basis state. Its observable pull
therefore depends only on the tested diagonal entry and the outcome effect. -/
namespace OwfCommit.V19EndLiftProofSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open V19HeavyWorkspaceSender V19GaugeProof.Bank V19PublicKey V19MotionProof
open V19FlowProofPlan V19PropagateProof V19HeavyParentInstrument V19FreshProofDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open SourceStopExecution V19ReadInstrument
open V19TrialDilation (effect)
open private OwfCommit.V19ReadInstrument.Read.squareKraus
  OwfCommit.V19ReadInstrument.Read.coordinate from V19ReadInstrument
open private OwfCommit.V19RootEstimatorSector.born_unique
  OwfCommit.V19RootEstimatorSector.born_extend from V19RootEstimatorSector

variable {d w e : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
  (L : Layout d w) (J : Instrument X d) (K : Instrument X L.dim)

def Resets (z : Fin d) : Prop :=
  ∀ A : X → Operator d, ipull J A = ipull J (fun x => (A x z z) • (1 : Operator d))

theorem resets_map {J : Instrument X d} {z : Fin d} (h : Resets J z) (f : X → Y) :
    Resets (RecorderMarginals.readout J f) z := by
  intro A
  rw [ipull_readout,ipull_readout]
  exact h _

theorem resets_read (R : Read X d e) (z : Fin d) : Resets (R.asInstrument z) z := by
  intro A
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let M := (R.asInstrument z).kraus x j
  have zero (a b : Fin d) (ne : a ≠ z) : M a b = 0 := by
    simp only [M, Read.asInstrument,OwfCommit.V19ReadInstrument.Read.squareKraus]
    split <;> simp [OwfCommit.V19ReadInstrument.Read.coordinate,ne]
  change Mᴴ * A x * M = Mᴴ * ((A x z z) • (1 : Operator d)) * M
  ext i k : 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases eq : a = z
  · subst a
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply congrArg (fun c : ℂ => c * M z k)
    apply Finset.sum_congr rfl
    intro b _
    by_cases eq : b = z
    · subst b; simp
    · simp [Matrix.conjTranspose_apply,zero _ _ eq]
  · simp [zero _ _ eq]

theorem resets_pull {J : Instrument X d} {z : Fin d} (h : Resets J z) (A : X → Operator d) :
    ipull J A = ∑ x, (A x z z) • effect J x := by
  rw [h A]
  simp only [ipull,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,effect,Finset.smul_sum]

theorem hermitian (x : X) : (effect J x).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [effect,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem effects (h : ∀ ρ, Quantum.law K ρ = Quantum.law J (L.reducedState ρ)) (x : X) :
    effect K x = up L (effect J x) := by
  have herm : (L.extend L (effect J x)).IsHermitian := by
    change (L.extend L (effect J x))ᴴ = _
    rw [Layout.extend_adj,(hermitian J x).eq]
  apply OwfCommit.V19RootEstimatorSector.born_unique (hermitian K x) herm
  intro ρ
  rw [OwfCommit.V19RootEstimatorSector.born_extend,
    ← V19PrivateRootTrial.law_effect,← V19PrivateRootTrial.law_effect,h]

theorem resets_factor (z : Fin L.dim)
    (h : ∀ ρ, Quantum.law K ρ = Quantum.law J (L.reducedState ρ))
    (hj : Resets J (L.coordinates z).1) (hk : Resets K z) : Factors L J K := by
  intro A
  rw [resets_pull hk,resets_pull hj,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [effects L J K h x,map_smul]
  have eq : up L (A x) z z = A x (L.coordinates z).1 (L.coordinates z).1 := by
    obtain ⟨⟨a,s⟩,rfl⟩ := L.coordinates.symm.surjective z
    rw [Equiv.apply_symm_apply]
    exact (L.extend_entry L (A x) a a s s).trans (ite_eq_left rfl)
  rw [eq]

end
end OwfCommit.V19EndLiftProofSource
