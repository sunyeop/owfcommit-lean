import OwfCommit.Circuits.Transcript.ActionBase
import OwfCommit.Circuits.Adaptive.VerifierPath
import OwfCommit.Extraction.CHV.StartupRouting

/-!
# Product coordinates for the private record register

The extra wires are a suffix of the physical circuit. The equality
of dimensions alone is insufficient for an entry computation. The
basis map below identifies the suffix with the second product index.
-/
namespace OwfCommit.TranscriptCircuit

open Matrix ClassicalInteraction ProverInstruments
open AdaptiveVerifier (transport transport_outcomes transport_report)
open CHVStartupWirePadding (pairBasis)
open TranscriptBridge (attach)
open CircuitContinuation (follow)
open scoped Kronecker Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 2600

open private OwfCommit.CHVStartupRouting.pair_index from OwfCommit.Extraction.CHV.StartupRouting
open private OwfCommit.TranscriptBridge.proj OwfCommit.TranscriptBridge.read
  from OwfCommit.Transcripts.Simulation.Memory

variable {d m r e : ℕ}

theorem pair_cast (q b : ℕ) (i : Fin (2^q)) (a : Fin (2^b)) :
    Fin.cast (Nat.pow_add 2 q b).symm (finProdFinEquiv (i,a)) = pairBasis q b (i,a) :=
  (OwfCommit.CHVStartupRouting.pair_index q b i a).symm

private theorem column_mul (V : Operator d) (W : Operator (d*m)) (a b : Fin m)
    (entry : ∀ i j c, W (finProdFinEquiv (i,c)) (finProdFinEquiv (j,a)) =
      if c = b then V i j else 0) :
    W * (OwfCommit.TranscriptBridge.read d a)ᴴ =
      (OwfCommit.TranscriptBridge.read d b)ᴴ * V := by
  ext t j : 1
  obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [Matrix.mul_apply,Matrix.mul_apply]
  change (∑ k, W (finProdFinEquiv (i,c)) k *
    star (if k = finProdFinEquiv (j,a) then (1 : ℂ) else 0)) =
      ∑ k, star (if finProdFinEquiv (i,c) = finProdFinEquiv (k,b) then (1 : ℂ) else 0) * V k j
  by_cases h : c = b <;> simp [apply_ite,h,entry]

/-- An identity for one Kraus operator. No trace or positivity assumption
on the input and no assumption about other columns of the enlarged
operator is needed. -/
theorem column_attach (V : Operator d) (W : Operator (d*m)) (a b : Fin m)
    (entry : ∀ i j c, W (finProdFinEquiv (i,c)) (finProdFinEquiv (j,a)) =
      if c = b then V i j else 0)
    (ρ : JointOperator d r) :
    extendReference (d*m) r W * attach a ρ * (extendReference (d*m) r W)ᴴ =
      attach b (extendReference d r V * ρ * (extendReference d r V)ᴴ) := by
  have lift : extendReference (d*m) r W * (OwfCommit.TranscriptBridge.proj d r a)ᴴ =
      (OwfCommit.TranscriptBridge.proj d r b)ᴴ * extendReference d r V := by
    change (W ⊗ₖ (1 : Operator r)) * (OwfCommit.TranscriptBridge.proj d r a)ᴴ =
      (OwfCommit.TranscriptBridge.proj d r b)ᴴ * (V ⊗ₖ (1 : Operator r))
    simp only [OwfCommit.TranscriptBridge.proj,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,column_mul V W a b entry]
  have dual := congrArg Matrix.conjTranspose lift
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at dual
  rw [attach,attach,← Matrix.mul_assoc,← Matrix.mul_assoc,lift]
  simp only [Matrix.mul_assoc,dual]

def index {S : Action Message d} (e : d = m) :
    Fin S.outcomes ≃ Fin (transport e S).outcomes :=
  finCongr (transport_outcomes e S).symm

theorem index_report (e : d = m) (S : Action Message d) (i : Fin S.outcomes) :
    (transport e S).report (index (S := S) e i) = S.report i := by
  subst m
  rfl

theorem index_branch (e : d = m) (S : Action Message d) (i : Fin S.outcomes)
    (ρ : JointOperator m r) :
    (transport e S).instrument.branch (index (S := S) e i) ρ =
      ∑ j, let K := extendReference m r
              ((S.instrument.kraus i j).submatrix (Fin.cast e.symm) (Fin.cast e.symm))
           K * ρ * Kᴴ := by
  subst m
  rfl

theorem Attaches.of_index {S : Action Message d} {T : Action Message (d*m)}
    {f : Fin m → Fin m} (u : Fin S.outcomes ≃ Fin T.outcomes)
    (label : ∀ i, T.report (u i) = S.report i)
    (branch : ∀ {r : ℕ} (i : Fin S.outcomes) (a : Fin m) (ρ : JointOperator d r),
      T.instrument.branch (u i) (attach a ρ) = attach (f a) (S.instrument.branch i ρ)) :
    Attaches S T f := by
  intro r a ρ K _
  unfold follow
  rw [← u.sum_comp]
  simp only [branch,label]

end
end OwfCommit.TranscriptCircuit
