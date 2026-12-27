import OwfCommit.Recording.Coverage.SourceMiss
import OwfCommit.Commitment.MaskCandidates
import OwfCommit.Recording.Coverage.LoggedFingerprint

/-! An actual missed heavy leaf identifies a recorder slot and a compatible
heavy image in the very table used at the source boundary. -/
namespace OwfCommit.ProtectedMiss

open NativeTape.Reader NativeHonestTree MaskCandidates PublicHashKey
open NativeSenderOpening SampledWitness
open scoped Classical
noncomputable section

private theorem regular_spec (widths : ℕ → NodeSpec × NodeSpec) (level start : ℕ)
    {id : ℕ} {N : NodeSpec} (mem : (id,N) ∈ firstSources (Shape.regular widths level start)) :
    N = (widths 0).1 := by
  induction level generalizing start with
  | zero =>
    exact congrArg Prod.snd (List.mem_singleton.mp mem)
  | succ level ih =>
    obtain ⟨jobs,hjobs,hm⟩ := List.mem_flatten.mp mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hjobs
    exact ih _ hm

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
variable {C : Circuit} (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
private abbrev layout := SourceCompletion.shape I.wire f n normal i
private abbrev jobs := firstSources (layout I f n i normal)

theorem source_width {id : ℕ} {N : NodeSpec} (mem : (id,N) ∈ jobs I f n i normal) :
    N.outputWidth = ThresholdParameters.output n 0 := by
  obtain ⟨l,member,found⟩ := List.mem_flatten.mp mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
  rw [regular_spec _ _ _ found]
  rfl

private theorem regular_count (widths : ℕ → NodeSpec × NodeSpec) (level start : ℕ) :
    (firstSources (Shape.regular widths level start)).length = 7^level := by
  induction level generalizing start with
  | zero => rfl
  | succ level ih =>
    simp [Shape.regular,firstSources,ih,pow_succ]
    omega

/-- All copies at a fixed security length have the same number of physical source slots. -/
theorem source_count :
    (jobs I f n i normal).length = ((A I f).inputPred n + 1) * 7^(ThresholdParameters.depth n) := by
  unfold jobs layout SourceCompletion.shape ExchangeGrammar.shapeAt ThresholdParameters.tree
  simp [Shape.thresholdTree,firstSources,List.length_flatten,List.map_ofFn,Function.comp_def,regular_count,
    ProtocolGrid.inputPred_eq I.wire f n]
  ring

theorem source_distinct : ((jobs I f n i normal).map Prod.fst).Nodup := by
  have ids : (layout I f n i normal).ids.Nodup := Shape.thresholdTree_ids_nodup _ _ _ _
  have all := TreeCandidates.jobs_distinct _ ids
  rw [List.map_append] at all
  exact all.of_append_left

include normal i in
theorem native_hash : ((A I f).primitives n).nodeHash = NativeTreeProtocol.nodeHash := by
  let h := (ProtocolGrid.normal_iff I.wire f n).mp normal
  exact ProtocolGrid.threshold_induction I.wire f n h ((A I f).copies.pair n i).1 ((A I f).copies.pair n i).2
    (fun _ H _ _ _ _ _ _ => H.nodeHash = NativeTreeProtocol.nodeHash) (fun _ => rfl)

variable {T sites padded estimates seeds indices fingerprints : ℕ}

theorem missed_record (positive : 1 ≤ n) (slack : ℕ)
    (size : (jobs I f n i normal).length ≤ sites) (capacity : 2^(ThresholdParameters.output n 0) ≤ indices)
    (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : RawSource.Raw T padded estimates seeds indices fingerprints)
    {t : Transcript} {mask : Message} {id : ℕ} {q : Report C (F.width n)}
    (clock : t.length = PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : SourceMiss.heavyMiss I f R n i normal positive (heavyLeaf I.wire f n normal i slack)
      (saved (sites := sites) I.wire f n normal i slack fingerprint t raw) id (some q)) :
    ∃ (site : Fin sites) (z : Fin indices) (y : Bits (d n)) (N : NodeSpec),
      (jobs I f n i normal)[site.val]? = some (id,N) ∧
      y ∈ heavyTable I.wire f n normal i slack t site z ∧
      LoggedCandidates.first (heavyTable I.wire f n normal i slack t) fingerprint raw site ≠ some z.val := by
  obtain ⟨r,word,N,job,valid,label,⟨y,pad,isHeavy⟩,absent,wire⟩ :=
    SourceMiss.heavyMiss_wire I f R n i normal positive _ _ clock extended miss
  obtain ⟨index,seed,idxEq,_,verified⟩ := TreeCandidates.record_label _
    (TreeCandidates.lookup_native I.wire f n normal i) _ _ _ valid label
  obtain ⟨k,hk,lookup⟩ := List.mem_iff_getElem.mp job
  let site : Fin sites := ⟨k,hk.trans_le size⟩
  have position : (jobs I f n i normal)[site.val]? = some (id,N) :=
    List.getElem?_eq_some_iff.mpr ⟨hk,lookup⟩
  let code := (PermutationDecoder.binary N.outputWidth) index
  let z : Fin indices := ⟨code.val,code.isLt.trans_le (by rwa [source_width I f n i normal job])⟩
  have dec : LoggedCandidates.decode N.outputWidth z.val = some r.index :=
    (LoggedCandidates.decode_encode index).trans (congrArg some idxEq)
  refine ⟨site,z,y,N,position,?_,?_⟩
  · unfold heavyTable
    change TreeCandidates.nodeWire (layout I f n i normal) (sourceWire I.wire f n normal i t) id =
      some r.transcript at wire
    exact (SourceHeavy.table_at (f n) (cut I.wire f n normal i slack) position wire dec).symm ▸ (by
      apply (SourceHeavy.mem_images ..).mpr
      refine ⟨isHeavy,seed,?_⟩
      rw [InteractiveHashing.verifyWireLabel,beq_iff_eq,idxEq,native_hash I f n i normal,← pad] at verified
      exact verified)
  · intro same
    exact absent (LoggedCandidates.leafWords_at (source_distinct I f n i normal) position _ same dec)

abbrev sitesAt := ((A I f).inputPred n + 1) * 7^(ThresholdParameters.depth n)
abbrev indicesAt (n : ℕ) := 2^(ThresholdParameters.output n 0)

/-- Substitute the source count, private index width, heavy-source slack and Toeplitz
fingerprint into the missed-record estimate. These parameters meet the required capacity
constraint. -/
theorem native_missed_record (positive : 1 ≤ n) (b : ℕ)
    (raw : RawSource.Raw T padded estimates (2^TreeSourceExtraction.fingerprintBits (d n) b)
      (indicesAt n) (2^b))
    {t : Transcript} {mask : Message} {id : ℕ} {q : Report C (F.width n)}
    (clock : t.length = PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : SourceMiss.heavyMiss I f R n i normal positive
      (heavyLeaf I.wire f n normal i (TreeSourceExtraction.heavySlack n))
      (saved (sites := sitesAt I f n) I.wire f n normal i (TreeSourceExtraction.heavySlack n)
        (LoggedFingerprint.fingerprint (d n) b) t raw) id (some q)) :
    ∃ (site : Fin (sitesAt I f n)) (z : Fin (indicesAt n)) (y : Bits (d n)) (N : NodeSpec),
      (jobs I f n i normal)[site.val]? = some (id,N) ∧
      y ∈ heavyTable I.wire f n normal i (TreeSourceExtraction.heavySlack n) t site z ∧
      LoggedCandidates.first
        (heavyTable I.wire f n normal i (TreeSourceExtraction.heavySlack n) t)
        (LoggedFingerprint.fingerprint (d n) b) raw site ≠ some z.val :=
  missed_record I f R n i normal positive _ (source_count I f n i normal).le le_rfl _ raw clock extended miss

end
end OwfCommit.ProtectedMiss
