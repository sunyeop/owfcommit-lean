import OwfCommit.Extraction.NativeIHLocalReplay
import OwfCommit.Recording.MixedRecording

/-!
# Averaging interactive hashing over public contexts

Keep the public context fixed throughout each replay. Exact agreement in every context of
positive probability identifies the mixed sender's pair success probability with the average
used in the recording certificate.
-/
namespace OwfCommit.NativeIHMixedReplay

open NativeIHSource NativeIHLocalReplay SourceStopExecution.Recorder
open scoped Classical ENNReal
noncomputable section

/-- Each public context runs its own source instruments, with its own
checkpoint, mask interpretation and heavy-set classifier. -/
structure Family (Θ Image : Type) (sites padded d estimates seeds indices fingerprints : ℕ) where
  operations : Θ → Operations sites padded d estimates seeds indices fingerprints Image
  start : Θ → Memory d

variable {Θ State Image : Type} {u m k T sites padded d e estimates seeds indices fingerprints : ℕ}
  (P : Program Θ State u m k T sites padded d estimates seeds indices fingerprints)
  (F : Family Θ Image sites padded e estimates seeds indices fingerprints)
  [Nonempty (Fin seeds)]

/-- For each public context of positive probability, compare initialization, the preparation
mixture and supported `Good` flags using the same context throughout replay. -/
structure Alignment (context : PMF Θ) where
  Checkpoint : Type
  [finiteCheckpoint : Fintype Checkpoint]
  atContext : ∀ θ, context θ ≠ 0 →
    CheckpointReplay (P := P) (F.operations θ) (F.start θ) (PMF.pure θ) Checkpoint

attribute [instance] Alignment.finiteCheckpoint

variable [Nonempty (Fin T)] [Nonempty (Fin padded)]

def Family.sampledPair (context : PMF Θ) : PMF Bool :=
  context.bind fun θ => (F.operations θ).sampledPair (F.start θ) T

def Family.pairAt (θ : Θ) : ℝ :=
  ((F.operations θ).sampledPair (F.start θ) T true).toReal

theorem Family.reassociate {Γ : Type} (context : PMF Γ) (read : Γ → Θ) :
    F.sampledPair (T := T) (context.map read) =
      context.bind (fun γ => (F.operations (read γ)).sampledPair (F.start (read γ)) T) := by
  simp only [Family.sampledPair, PMF.bind_map, Function.comp_def]

namespace Alignment

variable {P F} {context : PMF Θ} (A : Alignment P F context)

include A

theorem scoredAt (θ : Θ) (positive : context θ ≠ 0) :
    (P.jointAt θ).map P.score = (F.operations θ).sampledPair (F.start θ) T := by
  have replay := (A.atContext θ positive).toMixtureReplay.scored
  simpa only [Program.joint, PMF.pure_bind] using replay

theorem scored : (P.joint context).map P.score = F.sampledPair (T := T) context := by
  rw [Program.joint, PMF.map_bind, Family.sampledPair]
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro θ
  by_cases zero : context θ = 0
  · simp [zero]
  · rw [A.scoredAt θ zero]

theorem pairMass [Fintype Θ] : P.pairMass context = recordingAverage context (F.pairAt (T := T)) := by
  rw [Program.pairMass, A.scored, Family.sampledPair, recordingAverage, PMF.bind_apply,
    tsum_fintype, ENNReal.toReal_sum (fun θ _ => ENNReal.mul_ne_top (context.apply_ne_top θ)
      (((F.operations θ).sampledPair (F.start θ) T).apply_ne_top true))]
  simp only [Family.pairAt, ENNReal.toReal_mul]

/-- A finite public replay law plugs directly into the recording budget
with the exact CHV success parameter of the mixed sender. -/
def certificate [Fintype Θ] {W : ℕ} {s tol miss loss tau : ℝ}
    (missAt lossAt : Θ → ℝ)
    (component : ∀ θ, RecordingBoundsAt W s tol (missAt θ) (lossAt θ) (F.pairAt (T := T) θ) tau)
    (sourceLength : ∀ θ, (component θ).T = T)
    (miss_le : miss ≤ recordingAverage context missAt)
    (loss_le : loss ≤ recordingAverage context lossAt) :
    RecordingCertificate W s tol miss loss (P.pairMass context) tau :=
  .mixture {
    Context := Θ
    context := context
    missAt := missAt
    lossAt := lossAt
    pairAt := F.pairAt (T := T)
    component := component
    T := T
    sourceLength := sourceLength
    miss_le := miss_le
    loss_le := loss_le
    pair_eq := A.pairMass }

end Alignment
end
end OwfCommit.NativeIHMixedReplay
