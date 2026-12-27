import OwfCommit.Transcripts.Simulation.Log

/-!
# Classical relabeling with a reference

Measure the log and replace its value by the chosen label, acting as the
identity on private memory and the reference. When several entries have
the same image, their unnormalized joint states add.
-/
namespace OwfCommit.TranscriptBuffer
open ClassicalInteraction Matrix OutputChannel CompiledViews TranscriptBridge
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 380000

open private OwfCommit.TranscriptBridge.read OwfCommit.TranscriptBridge.read_mul
  OwfCommit.TranscriptBridge.proj from OwfCommit.Transcripts.Simulation.Memory
open private OwfCommit.CompiledViews.flatten_conjugate from OwfCommit.Simulation.CompiledViews

local notation "R₀" => OwfCommit.TranscriptBridge.read
local notation "P₀" => OwfCommit.TranscriptBridge.proj

variable {d k m r : ℕ}

private def move (d : ℕ) (f : Fin k → Fin m) (b : Fin k) :
    Matrix (Fin (d*m)) (Fin (d*k)) ℂ :=
  (R₀ d (f b))ᴴ * R₀ d b

private theorem norm (d : ℕ) (f : Fin k → Fin m) (b : Fin k) :
    (move d f b)ᴴ * move d f b = (R₀ d b)ᴴ * R₀ d b := by
  simp only [move,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R₀ d (f b)),OwfCommit.TranscriptBridge.read_mul,
    ite_eq_left rfl,Matrix.one_mul]

/-- Apply `f` to the measured register value. Each input value contributes
one Kraus operator, even when `f` is many-to-one. -/
def relabel (d : ℕ) (f : Fin k → Fin m) : Channel (d*k) (d*m) where
  rank := k
  kraus := move d f
  complete := by
    simp only [norm]
    exact (discard d k).complete

private theorem move_apply (f : Fin k → Fin m) (σ : JointOperator (d*k) r) (b : Fin k) :
    let K := move d f b ⊗ₖ (1 : Operator r)
    K * σ * Kᴴ = attach (f b) (sector b b σ) := by
  have lift : move d f b ⊗ₖ (1 : Operator r) = (P₀ d r (f b))ᴴ * P₀ d r b := by
    rw [OwfCommit.TranscriptBridge.proj,OwfCommit.TranscriptBridge.proj,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rfl
  simp only [lift,attach,sector,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem relabel_apply (f : Fin k → Fin m) (σ : JointOperator (d*k) r) :
    (withReference (relabel d f) r).apply (jointToOperator σ) =
      jointToOperator (∑ b, attach (f b) (sector b b σ)) := by
  have h : (withReference (relabel d f) r).apply (jointToOperator σ) =
      ∑ b, jointToOperator (attach (f b) (sector b b σ)) := by
    apply Finset.sum_congr rfl
    intro b _
    exact (OwfCommit.CompiledViews.flatten_conjugate (move d f b) σ).symm.trans
      (congrArg jointToOperator (move_apply f σ b))
  rw [h]
  ext i j : 1
  simp only [jointToOperator,Matrix.submatrix_apply,Matrix.sum_apply]

end
end OwfCommit.TranscriptBuffer
