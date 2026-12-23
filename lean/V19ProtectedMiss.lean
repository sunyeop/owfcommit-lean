import V19SourceMiss
import V19MaskCandidates
import V19LoggedFingerprint

/-! An actual missed heavy leaf identifies a recorder slot and a compatible
heavy image in the very table used at the source boundary. -/
namespace OwfCommit.V19ProtectedMiss

open NativeTape.Reader NativeHonestTree V19MaskCandidates V19PublicKey
open NativeSenderOpening V19SampledWitness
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
private abbrev A := V19Grid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
private abbrev layout := V19SourceClock.shape I.wire f n normal i
private abbrev jobs := firstSources (layout I f n i normal)

theorem source_width {id : ℕ} {N : NodeSpec} (mem : (id,N) ∈ jobs I f n i normal) :
    N.outputWidth = V19Parameters.output n 0 := by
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
    (jobs I f n i normal).length = ((A I f).inputPred n + 1) * 7^(V19Parameters.depth n) := by
  unfold jobs layout V19SourceClock.shape V19Abort.shapeAt V19Parameters.tree
  simp [Shape.v19,firstSources,List.length_flatten,List.map_ofFn,Function.comp_def,regular_count,
    V19Grid.inputPred_eq I.wire f n]
  ring

theorem source_distinct : ((jobs I f n i normal).map Prod.fst).Nodup := by
  have ids : (layout I f n i normal).ids.Nodup := Shape.v19_ids_nodup _ _ _ _
  have all := V19TreeCandidates.jobs_distinct _ ids
  rw [List.map_append] at all
  exact all.of_append_left

include normal i in
theorem native_hash : ((A I f).primitives n).nodeHash = NativeTreeProtocol.nodeHash := by
  let h := (V19Grid.normal_iff I.wire f n).mp normal
  exact V19Grid.threshold_induction I.wire f n h ((A I f).copies.pair n i).1 ((A I f).copies.pair n i).2
    (fun _ H _ _ _ _ _ _ => H.nodeHash = NativeTreeProtocol.nodeHash) (fun _ => rfl)

variable {T sites padded estimates seeds indices fingerprints : ℕ}

theorem missed_record (positive : 1 ≤ n) (slack : ℕ)
    (size : (jobs I f n i normal).length ≤ sites) (capacity : 2^(V19Parameters.output n 0) ≤ indices)
    (fingerprint : Fin seeds → Bits (d n) → Fin fingerprints)
    (raw : V19RawSource.Raw T padded estimates seeds indices fingerprints)
    {t : Transcript} {mask : Message} {id : ℕ} {q : Report C (F.width n)}
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : V19SourceMiss.heavyMiss I f R n i normal positive (heavyLeaf I.wire f n normal i slack)
      (saved (sites := sites) I.wire f n normal i slack fingerprint t raw) id (some q)) :
    ∃ (site : Fin sites) (z : Fin indices) (y : Bits (d n)) (N : NodeSpec),
      (jobs I f n i normal)[site.val]? = some (id,N) ∧
      y ∈ heavyTable I.wire f n normal i slack t site z ∧
      V19LoggedCandidates.first (heavyTable I.wire f n normal i slack t) fingerprint raw site ≠ some z.val := by
  obtain ⟨r,word,N,job,valid,label,⟨y,pad,isHeavy⟩,absent,wire⟩ :=
    V19SourceMiss.heavyMiss_wire I f R n i normal positive _ _ clock extended miss
  obtain ⟨index,seed,idxEq,_,verified⟩ := V19TreeCandidates.record_label _
    (V19TreeCandidates.lookup_native I.wire f n normal i) _ _ _ valid label
  obtain ⟨k,hk,lookup⟩ := List.mem_iff_getElem.mp job
  let site : Fin sites := ⟨k,hk.trans_le size⟩
  have position : (jobs I f n i normal)[site.val]? = some (id,N) :=
    List.getElem?_eq_some_iff.mpr ⟨hk,lookup⟩
  let code := (PermutationDecoder.binary N.outputWidth) index
  let z : Fin indices := ⟨code.val,code.isLt.trans_le (by rwa [source_width I f n i normal job])⟩
  have dec : V19LoggedCandidates.decode N.outputWidth z.val = some r.index :=
    (V19LoggedCandidates.decode_encode index).trans (congrArg some idxEq)
  refine ⟨site,z,y,N,position,?_,?_⟩
  · unfold heavyTable
    change V19TreeCandidates.nodeWire (layout I f n i normal) (sourceWire I.wire f n normal i t) id =
      some r.transcript at wire
    exact (V19SourceHeavy.table_at (f n) (cut I.wire f n normal i slack) position wire dec).symm ▸ (by
      apply (V19SourceHeavy.mem_images ..).mpr
      refine ⟨isHeavy,seed,?_⟩
      rw [InteractiveHashing.verifyWireLabel,beq_iff_eq,idxEq,native_hash I f n i normal,← pad] at verified
      exact verified)
  · intro same
    exact absent (V19LoggedCandidates.leafWords_at (source_distinct I f n i normal) position _ same dec)

abbrev sitesAt := ((A I f).inputPred n + 1) * 7^(V19Parameters.depth n)
abbrev indicesAt (n : ℕ) := 2^(V19Parameters.output n 0)

/-- The v19 source count, private-index width, heavy slack and Toeplitz
fingerprint instantiate the missed-record event without a capacity premise. -/
theorem native_missed_record (positive : 1 ≤ n) (b : ℕ)
    (raw : V19RawSource.Raw T padded estimates (2^V19SourceExtraction.fingerprintBits (d n) b)
      (indicesAt n) (2^b))
    {t : Transcript} {mask : Message} {id : ℕ} {q : Report C (F.width n)}
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : V19SourceMiss.heavyMiss I f R n i normal positive
      (heavyLeaf I.wire f n normal i (V19SourceExtraction.heavySlack n))
      (saved (sites := sitesAt I f n) I.wire f n normal i (V19SourceExtraction.heavySlack n)
        (V19LoggedFingerprint.fingerprint (d n) b) t raw) id (some q)) :
    ∃ (site : Fin (sitesAt I f n)) (z : Fin (indicesAt n)) (y : Bits (d n)) (N : NodeSpec),
      (jobs I f n i normal)[site.val]? = some (id,N) ∧
      y ∈ heavyTable I.wire f n normal i (V19SourceExtraction.heavySlack n) t site z ∧
      V19LoggedCandidates.first
        (heavyTable I.wire f n normal i (V19SourceExtraction.heavySlack n) t)
        (V19LoggedFingerprint.fingerprint (d n) b) raw site ≠ some z.val :=
  missed_record I f R n i normal positive _ (source_count I f n i normal).le le_rfl _ raw clock extended miss

end
end OwfCommit.V19ProtectedMiss
