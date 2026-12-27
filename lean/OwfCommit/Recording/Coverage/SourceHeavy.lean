import OwfCommit.Recording.Coverage.LoggedCandidates
import OwfCommit.Extraction.HeavyTransfer

/-! The protected IH transcript defines the heavy images at each source
and private index used to interpret the fingerprint in the stopped log. -/
namespace OwfCommit.SourceHeavy

open NativeTape.Reader NativeHonestTree
open scoped Classical ENNReal
noncomputable section

variable {n d : ℕ} (f : Bits n → Bits d) (cut : ℕ)

/-- Here cut is the sum of the public bucket threshold and its slack. -/
def heavy (y : Bits d) : Prop := 1 / (2 : ℝ)^cut ≤ HeavyTransfer.imageMass f y

/-- The IH label contains the entire seed followed by its hash output. -/
def compatible (N : NodeSpec) (wire : Transcript) (index : Message) (y : Bits d) : Prop :=
  ∃ seed : Bits N.seedWidth,
    InteractiveHashing.wireLookup N.challenges N.outputWidth wire index =
      some (List.ofFn seed ++ NativeTreeProtocol.nodeHash N.hashWidth (List.ofFn seed)
        (ThresholdParameters.pad (ThresholdParameters.inputWidth n d) y))

def images (N : NodeSpec) (wire : Transcript) (index : Message) : Finset (Bits d) :=
  Finset.univ.filter fun y => heavy f cut y ∧ compatible (n := n) N wire index y

@[simp] theorem mem_images (N : NodeSpec) (wire : Transcript) (index : Message) (y : Bits d) :
    y ∈ images f cut N wire index ↔ heavy f cut y ∧ compatible (n := n) N wire index y := by
  simp [images]

theorem card_heavy :
    ((Finset.univ.filter (heavy f cut)).card : ℝ) ≤ (2 : ℝ)^cut := by
  let μ := (PMF.uniformOfFintype (Bits n)).map f
  have total : (∑ y : Bits d, HeavyTransfer.imageMass f y) = 1 := by
    change (∑ y, (μ y).toReal) = 1
    rw [← ENNReal.toReal_sum (fun y _ => μ.apply_ne_top y),
      ← tsum_fintype (L := SummationFilter.unconditional (Bits d)), μ.tsum_coe, ENNReal.toReal_one]
  let H := Finset.univ.filter (heavy f cut)
  have bound : ∑ y ∈ H, 1 / (2 : ℝ)^cut ≤ 1 := by
    refine (Finset.sum_le_sum (s := H) (g := HeavyTransfer.imageMass f)
      (fun y hy => (Finset.mem_filter.mp hy).2)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => ENNReal.toReal_nonneg)).trans_eq total
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one_div] at bound
  exact (div_le_iff₀ (by positivity)).mp bound |>.trans_eq (one_mul _)

theorem card_images (N : NodeSpec) (wire : Transcript) (index : Message) :
    ((images f cut N wire index).card : ℝ) ≤ (2 : ℝ)^cut := by
  apply le_trans _ (card_heavy f cut)
  exact_mod_cast Finset.card_le_card (show images f cut N wire index ⊆ _ from
    fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_images ..).mp hy).1⟩)

/-- The physical source number is the position in the chronological list.
A missing transcript, source, or out-of-range index gives an empty set. -/
def table {sites indices : ℕ} (jobs : Jobs) (node : ℕ → Option Transcript)
    (site : Fin sites) (z : Fin indices) : Finset (Bits d) :=
  (((jobs[site.val]?).bind fun job => do
    let wire ← node job.1
    let index ← LoggedCandidates.decode job.2.outputWidth z.val
    pure (images f cut job.2 wire index))).getD ∅

theorem table_at {sites indices : ℕ} {jobs : Jobs} {node : ℕ → Option Transcript}
    {site : Fin sites} {z : Fin indices} {id : ℕ} {N : NodeSpec} {wire : Transcript} {idx : Message}
    (siteJob : jobs[site.val]? = some (id,N)) (wireAt : node id = some wire)
    (indexAt : LoggedCandidates.decode N.outputWidth z.val = some idx) :
    table f cut jobs node site z = images f cut N wire idx := by
  simp [table,siteJob,wireAt,indexAt]

end
end OwfCommit.SourceHeavy
