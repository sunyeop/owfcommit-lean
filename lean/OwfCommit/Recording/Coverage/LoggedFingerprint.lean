import OwfCommit.Recording.Coverage.SourceHeavy
import OwfCommit.Extraction.TreeSourceExtraction

/-! Positivity of a native logged record and its collision probability for
a fresh uniformly sampled Toeplitz fingerprint seed. -/
namespace OwfCommit.LoggedFingerprint

open TreeSourceExtraction SourceStopExecution.Recorder
open scoped Classical ENNReal
noncomputable section

def fingerprint (d b : ℕ) (g : Fin (2^fingerprintBits d b)) (y : Bits d) : Fin (2^b) :=
  (fingerprints d b).experiment.hash g ((fingerprints d b).value y)

@[simp] theorem positive_iff {d b sites padded estimates indices : ℕ}
    (heavy : Fin sites → Fin indices → Finset (Bits d)) (c : Fin sites) (slot : Fin padded)
    (same : slot.val = c.val) (e : Fin estimates) (g : Fin (2^fingerprintBits d b))
    (z : Fin indices) (y : Bits d) (ok : Bool) :
    LoggedCandidates.readPositive heavy (fingerprint d b) slot
        (some (e,g,some (z,fingerprint d b g y),ok)) = some z.val ↔
      fingerprint d b g y ∈ (heavy c z).image (fingerprint d b g) := by
  have bound : slot.val < sites := same.trans_lt c.isLt
  have id : (⟨slot.val,bound⟩ : Fin sites) = c := Fin.ext same
  simp [LoggedCandidates.readPositive,Operations.observed,bound,id]

/-- A heavy image compatible with this very IH index always produces a
positive record, including branches on which the subsequent repair fails. -/
theorem heavy_positive {d b sites padded estimates indices : ℕ}
    (heavy : Fin sites → Fin indices → Finset (Bits d)) (c : Fin sites) (slot : Fin padded)
    (same : slot.val = c.val) (e : Fin estimates) (g : Fin (2^fingerprintBits d b))
    (z : Fin indices) (y : Bits d) (ok : Bool) (listed : y ∈ heavy c z) :
    LoggedCandidates.readPositive heavy (fingerprint d b) slot
        (some (e,g,some (z,fingerprint d b g y),ok)) = some z.val :=
  (positive_iff heavy c slot same e g z y ok).mpr (Finset.mem_image_of_mem _ listed)

/-- The exact uniform seed marginal of the logged test is bounded by the
size of the protected index's bucket divided by the fingerprint range. -/
theorem false_positive {d b sites padded estimates indices : ℕ}
    (heavy : Fin sites → Fin indices → Finset (Bits d)) (c : Fin sites) (slot : Fin padded)
    (same : slot.val = c.val) (e : Fin estimates) (z : Fin indices)
    (y : Bits d) (repair : Fin (2^fingerprintBits d b) → Bool) (outside : y ∉ heavy c z) :
    (((PMF.uniformOfFintype (Fin (2^fingerprintBits d b))).map (fun g => decide
      (LoggedCandidates.readPositive heavy (fingerprint d b) slot
        (some (e,g,some (z,fingerprint d b g y),repair g)) = some z.val))) true).toReal ≤
      (heavy c z).card / (2 : ℝ)^b := by
  let F := fingerprints d b
  let bucket := (heavy c z).map F.value.toEmbedding
  have out : F.value y ∉ bucket := by simpa [bucket] using outside
  have bound := F.experiment.positive_le bucket out
  have hits (g : Fin (2^fingerprintBits d b)) :
      (heavy c z).image (fingerprint d b g) = bucket.image (F.experiment.hash g) := by
    rw [show bucket = (heavy c z).image F.value from Finset.map_eq_image .., Finset.image_image]
    rfl
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (fun g _ => by
    split_ifs <;> simp)]
  calc
    _ = F.experiment.positive bucket (F.value y) := by
      unfold FingerprintExperiment.positive
      apply Finset.sum_congr rfl
      intro g _
      have flag := positive_iff heavy c slot same e g z y (repair g)
      rw [hits g] at flag
      by_cases test : F.experiment.hash g (F.value y) ∈ bucket.image (F.experiment.hash g)
      · simp [flag.mpr test,test]
        simpa using (fingerprint_seed_mass d b g).symm
      · simp [mt flag.mp test,test]
    _ ≤ _ := by simpa [bucket,F] using bound

end
end OwfCommit.LoggedFingerprint
