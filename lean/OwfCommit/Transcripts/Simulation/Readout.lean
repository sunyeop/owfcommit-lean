import OwfCommit.Transcripts.Simulation.Log

/-!
# Returning a classical transcript and dropping the statement register

The graph protocol acts on `(private × statement) × log`. Its source view
returns `private × log`, jointly with the untouched reference. The channel
is the same on the simulated and real arms. It measures the output log
even when the rewind leaves coherence between different log values.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction Matrix OutputChannel CompiledViews
open scoped ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 600000

variable {d w m r : ℕ}

open private OwfCommit.TranscriptBridge.read OwfCommit.TranscriptBridge.read_mul
  OwfCommit.TranscriptBridge.proj from OwfCommit.Transcripts.Simulation.Memory
open private OwfCommit.CompiledViews.flatten_conjugate from OwfCommit.Simulation.CompiledViews

private def keepK (d : ℕ) (a : Fin m) (b : Fin w) :
    Matrix (Fin (d*m)) (Fin ((d*w)*m)) ℂ :=
  (OwfCommit.TranscriptBridge.read d a)ᴴ * OwfCommit.TranscriptBridge.read d b * OwfCommit.TranscriptBridge.read (d*w) a

private theorem keepK_norm (d : ℕ) (a : Fin m) (b : Fin w) :
    (keepK d a b)ᴴ * keepK d a b =
      (OwfCommit.TranscriptBridge.read (d*w) a)ᴴ * ((OwfCommit.TranscriptBridge.read d b)ᴴ * OwfCommit.TranscriptBridge.read d b) * OwfCommit.TranscriptBridge.read (d*w) a := by
  let K := OwfCommit.TranscriptBridge.read d b
  let R := OwfCommit.TranscriptBridge.read (d*w) a
  let U := OwfCommit.TranscriptBridge.read d a
  have UU : U * Uᴴ = 1 := by simp [U,OwfCommit.TranscriptBridge.read_mul]
  change (Uᴴ * K * R)ᴴ * (Uᴴ * K * R) = Rᴴ * (Kᴴ * K) * R
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, UU, Matrix.one_mul]

private theorem sum_pairs {E : Type} [AddCommMonoid E] (f : Fin m → Fin w → E) :
    (∑ i : Fin (m*w), f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      ∑ a, ∑ b, f a b := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

/-- The log is read in the computational basis. The temporary statement
register is traced out, with neither operation accessing the reference. -/
def keep (d w m : ℕ) : Channel ((d*w)*m) (d*m) where
  rank := m*w
  kraus i := keepK d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  complete := by
    rw [sum_pairs (fun (a : Fin m) (b : Fin w) => (keepK d a b)ᴴ * keepK d a b)]
    have complete : ∑ b : Fin w, (OwfCommit.TranscriptBridge.read d b)ᴴ * OwfCommit.TranscriptBridge.read d b = 1 := (discard d w).complete
    simp only [keepK_norm,← Matrix.sum_mul,← Matrix.mul_sum,complete,Matrix.mul_one]
    exact (discard (d*w) m).complete

/-- Product-indexed output of the private readout. -/
def returned (σ : JointOperator ((d*w)*m) r) : JointOperator (d*m) r :=
  ∑ a : Fin m, attach a (forget (sector a a σ))

private theorem keepK_apply (σ : JointOperator ((d*w)*m) r) (a : Fin m) (b : Fin w) :
    let K := keepK d a b ⊗ₖ (1 : Operator r)
    K * σ * Kᴴ = attach a (sector b b (sector a a σ)) := by
  have lift : keepK d a b ⊗ₖ (1 : Operator r) =
      (OwfCommit.TranscriptBridge.proj d r a)ᴴ * OwfCommit.TranscriptBridge.proj d r b * OwfCommit.TranscriptBridge.proj (d*w) r a := by
    rw [OwfCommit.TranscriptBridge.proj,OwfCommit.TranscriptBridge.proj,OwfCommit.TranscriptBridge.proj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rfl
  simp only [lift,attach,sector,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem keep_apply (σ : JointOperator ((d*w)*m) r) :
    (withReference (keep d w m) r).apply (jointToOperator σ) =
      jointToOperator (returned σ) := by
  let f (a : Fin m) (b : Fin w) :=
    let K := keepK d a b ⊗ₖ (1 : Operator r)
    jointToOperator (K * σ * Kᴴ)
  have hk (a : Fin m) (b : Fin w) :
      f a b = jointToOperator (attach a (sector b b (sector a a σ))) :=
    congrArg jointToOperator (keepK_apply σ a b)
  have lifted : (withReference (keep d w m) r).apply (jointToOperator σ) =
      ∑ a, ∑ b, f a b := by
    rw [← sum_pairs f]
    exact Finset.sum_congr rfl fun i _ =>
      (OwfCommit.CompiledViews.flatten_conjugate ((keep d w m).kraus i) σ).symm
  rw [lifted]
  simp_rw [hk]
  ext i j : 1
  simp only [returned,forget,attach_sum,jointToOperator,Matrix.submatrix_apply,Matrix.sum_apply]

theorem sector_returned (σ : JointOperator ((d*w)*m) r) (a b : Fin m) :
    sector a b (returned σ) =
      if a = b then forget (sector a a σ) else (0 : JointOperator d r) := by
  rw [returned,sector_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [sector_attach,eq_comm]
  · intro c _ ne
    simp [sector_attach,Ne.symm ne]

theorem returned_classical (σ : JointOperator ((d*w)*m) r) : ClassicalLog (returned σ) :=
  fun a b ne => (sector_returned σ a b).trans (ite_eq_right ne)

theorem forget_returned (σ : JointOperator ((d*w)*m) r) :
    forget (returned σ) = (forget (forget σ) : JointOperator d r) := by
  rw [returned,forget_sum]
  simp only [forget_attach]
  exact (forget_sum _ _).symm

theorem returned_attach (a : Fin m) (σ : JointOperator (d*w) r) :
    returned (attach a σ) = attach a (forget σ : JointOperator d r) := by
  rw [returned,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [sector_attach]
  · intro b _ ne
    rw [sector_attach,ite_eq_right (fun h => ne h.1)]
    simp [attach]

theorem returned_sum {ι : Type} (s : Finset ι) (σ : ι → JointOperator ((d*w)*m) r) :
    returned (∑ i ∈ s, σ i) = (∑ i ∈ s, returned (σ i) : JointOperator (d*m) r) := by
  simp only [returned,sector_sum,forget_sum,attach_sum]
  exact Finset.sum_comm

end
end OwfCommit.TranscriptBridge
