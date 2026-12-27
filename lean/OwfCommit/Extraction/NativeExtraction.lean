import OwfCommit.Extraction.NativeIHLocalReplay
import OwfCommit.Extraction.NativeSourceInversion
import OwfCommit.Recording.RecorderArgument

/-!
# Source extraction from recorded openings

The local extraction test and the fingerprint count use the same target and observed
fingerprint. Replay from a checkpoint identifies the mass of distinct pairs in this test with
that of the compiler's recorder.
-/
namespace OwfCommit.NativeSecurity
open RecorderArgument NativeSourceInversion NativeIHRecordedReplay
open scoped Classical ENNReal
noncomputable section

/-- The finite source reduction for the same recorder used by the compiler.
The terminal family is indexed by the public context, target seed and tag.
Only the local CHV estimate is used from the external extraction theorem. -/
structure SourceData {n d : ℕ} (K : Machines) (f : Bits n → Bits d)
    (run : Bits d → PMF (Option (Bits n))) (tau floor : ℝ) where
  bucket : ℝ
  bucket_pos : 0 < bucket
  range_pos : 0 < K.fingerprints
  readout : NativeSourceInversion.Family f bucket K.fingerprints
  lengths : CommonLengths readout
  rounds : ℕ
  labelWidth : (lengths.q : ℕ) = lengths.k + rounds
  State : Type
  privateDimension : ℕ
  ih : NativeIHSource.Program (Fin readout.schedule.contexts) State d rounds lengths.k K.T
    K.sites (K.paddedPred+1) privateDimension K.estimates (K.seedsPred+1) K.indices K.fingerprints
  constant : ℕ+
  chv : ih.CHV readout.schedule.contextLaw readout.terminal constant
  registers : Fin (K.seedsPred+1) ≃ Fin readout.fingerprints.experiment.seeds
  fingerprint : ∀ θ g y, ih.format.fingerprint θ g y =
    readout.fingerprints.experiment.hash (registers g) (readout.fingerprints.value y)
  target : readout.Context → Bits (lengths.k + rounds)
  targetSeed : ∀ v, List.ofFn (ih.format.labelSeed v.1 (target v)) = List.ofFn v.2.1
  targetTag : ∀ v, List.ofFn (ih.format.labelTag v.1 (target v)) = List.ofFn v.2.2
  compatible : ∀ v y, y ∈ ih.format.compatible v.1 (target v) ↔
    readout.schedule.heavy f v.1 y ∧ readout.schedule.label v.1 v.2.1 y = v.2.2
  implementation : ∀ y, readout.transfer.inverterLaw y = run y
  threshold_pos : 0 < tau
  rangeBudget : (1 : ℝ) / K.fingerprints ≤ (tau^2 / ((constant : ℝ)*lengths.M*lengths.q^2) / bucket)/2
  floorBudget : floor ≤ (tau^2 / ((constant : ℝ)*lengths.M*lengths.q^2) / bucket)/2

namespace SourceData
variable {n d : ℕ} {K : Machines} {f : Bits n → Bits d} {run : Bits d → PMF (Option (Bits n))}
  {tau floor : ℝ} (S : SourceData K f run tau floor)

/-- The proof-only CHV test and the fingerprint bucket count read the
same public target and observed fingerprint, even on a light input. -/
theorem targetGood (v : S.readout.Context) (g : Fin (K.seedsPred+1)) (y : Bits d) :
    S.ih.format.Good (S.target v) (v.1,g,S.ih.format.fingerprint v.1 g y) ↔
      S.readout.fingerprints.positive (S.readout.schedule.heavy f v.1)
        (fun z => S.readout.schedule.label v.1 v.2.1 z = v.2.2) y (S.registers g) := by
  unfold NativeIHSource.Format.Good Fingerprints.positive
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,eq⟩
    refine ⟨S.readout.fingerprints.value x, ?_, ?_⟩
    · rw [Fingerprints.mem_bucket,Equiv.symm_apply_apply]
      exact (S.compatible v x).mp hx
    · simpa only [S.fingerprint] using eq
  · rintro ⟨x,hx,eq⟩
    refine ⟨S.readout.fingerprints.value.symm x,(S.compatible v _).mpr
      ((S.readout.fingerprints.mem_bucket _ _ x).mp hx),?_⟩
    simpa only [S.fingerprint,Equiv.apply_symm_apply] using eq

def ofPairMass {pair : ℝ} (measured : S.ih.pairMass S.readout.schedule.contextLaw = pair) :
    SourceExtractionAt f run pair tau floor := by
  let range : ℕ+ := ⟨K.fingerprints,S.range_pos⟩
  have bound (h : tau ≤ pair) :
      tau^2 / ((S.constant : ℝ)*S.lengths.M*S.lengths.q^2) ≤ S.readout.terminal.originalMass := by
    rw [← measured] at h
    have external := S.chv.bound tau S.threshold_pos h
    simpa only [CommonLengths.M,PNat.mk_coe,Nat.cast_pow,Nat.cast_ofNat,S.labelWidth] using external
  rw [← funext S.implementation]
  exact S.readout.certificate range S.constant S.lengths.M S.lengths.q S.bucket_pos S.threshold_pos
    bound S.rangeBudget S.floorBudget

end SourceData

structure Source {n d : ℕ} (K : Machines) (f : Bits n → Bits d)
    (run : Bits d → PMF (Option (Bits n))) (tau floor : ℝ) extends SourceData K f run tau floor where
  checkpoint : Type
  finiteCheckpoint : Fintype checkpoint
  replay : letI := finiteCheckpoint
           NativeIHLocalReplay.CheckpointReplay (P := ih) K.source K.start readout.schedule.contextLaw checkpoint

def Source.extraction {n d : ℕ} {K : Machines} {f : Bits n → Bits d}
    {run : Bits d → PMF (Option (Bits n))} {tau floor : ℝ} (S : Source K f run tau floor) :
    SourceExtractionAt f run (K.source.sampledPair K.start K.T true).toReal tau floor := by
  let _ := S.finiteCheckpoint
  exact S.toSourceData.ofPairMass S.replay.toMixtureReplay.pairMass
end
end OwfCommit.NativeSecurity
