import V19HeavySourceContinuation

/-! Reindex the measured source-miss indicators by physical chronological
slots, retaining exactly the same report for all sites. -/
namespace OwfCommit.V19HeavyReportCount

open NativeSenderOpening NativeTape.Reader NativeHonestTree V19PublicKey V19SampledWitness
open V19HeavySourceContinuation V19CausalIH ProverInstruments
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)

private abbrev layout := V19SourceClock.shape I.wire f n normal i
private abbrev jobs := firstSources (layout I f n i normal)
private abbrev slots := V19ProtectedMiss.sitesAt I f n
private abbrev indices := V19ProtectedMiss.indicesAt n
private abbrev slack := V19SourceExtraction.heavySlack n
private abbrev Sources := V19SourceMiss.sourceIds I f n i normal

/-- The first-source job at this native chronological slot. -/
def slotJob (c : Fin (slots I f n)) : ℕ × NodeSpec :=
  (jobs I f n i normal).get ⟨c.val, by
    rw [show (jobs I f n i normal).length = slots I f n from V19ProtectedMiss.source_count I f n i normal]
    exact c.isLt⟩

theorem slotJob_at (c : Fin (slots I f n)) :
    (jobs I f n i normal)[c.val]? = some (slotJob I f n i normal c) :=
  List.getElem?_eq_some_iff.mpr ⟨_,rfl⟩

private def slotId (c : Fin (slots I f n)) : Sources I f n i normal :=
  ⟨(slotJob I f n i normal c).1,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_of_getElem? (slotJob_at I f n i normal c),rfl⟩)⟩

/-- Each reachable source ID occurs once in the chronological recorder. -/
def slotEquiv : Fin (slots I f n) ≃ Sources I f n i normal :=
  Equiv.ofBijective (slotId I f n i normal) (by
    constructor
    · intro a b eq
      have size : (jobs I f n i normal).length = slots I f n := V19ProtectedMiss.source_count I f n i normal
      have aLt : a.val < ((jobs I f n i normal).map Prod.fst).length := by
        simpa only [List.length_map,size] using a.isLt
      have bLt : b.val < ((jobs I f n i normal).map Prod.fst).length := by
        simpa only [List.length_map,size] using b.isLt
      have same : ((jobs I f n i normal).map Prod.fst)[a.val]'aLt =
          ((jobs I f n i normal).map Prod.fst)[b.val]'bLt := by
        simpa only [List.getElem_map,slotId,slotJob,List.get_eq_getElem] using congrArg Subtype.val eq
      exact Fin.ext ((V19ProtectedMiss.source_distinct I f n i normal).getElem_inj.mp same)
    · intro id
      obtain ⟨job,present,name⟩ := List.mem_map.mp (List.mem_toFinset.mp id.property)
      obtain ⟨k,hk,read⟩ := List.mem_iff_getElem.mp present
      have size : (jobs I f n i normal).length = slots I f n := V19ProtectedMiss.source_count I f n i normal
      let c : Fin (slots I f n) := ⟨k, size ▸ hk⟩
      have chosen : slotJob I f n i normal c = job := by exact read
      exact ⟨c, Subtype.ext (show (slotJob I f n i normal c).1 = id.val by rwa [chosen])⟩)

variable {C : Circuit} {T padded estimates : ℕ} (b : ℕ)
private abbrev Raw := V19RawSource.Raw T padded estimates (2^V19SourceExtraction.fingerprintBits (d n) b)
  (indices n) (2^b)
private abbrev Reports := Option (Report C (F.width n))
private abbrev fingerprint := V19LoggedFingerprint.fingerprint (d n) b
private abbrev table (t : Transcript) := V19MaskCandidates.heavyTable (sites := slots I f n) (indices := indices n)
  I.wire f n normal i (slack n) t

/-- Project the actual measured source tag to its private index and OWF
image, checking that it names this chronological slot. -/
def observation (report : Reports (F := F) (C := C) n) (slot : Fin (slots I f n)) :
    Option (Fin (indices n) × Bits (d n)) :=
  (report.bind (tagAt I f n i normal slot.val)).bind fun tag =>
    if tag.id = (slotJob I f n i normal slot).1 then some (tag.index,f n tag.preimage) else none
/-- A measured report identifies an accepted tag at this site with a value
in its actual protected heavy bucket and a different earlier saved index. -/
def tagMiss (raw : Raw (d := d) n (T := T) (padded := padded) (estimates := estimates) b)
    (t : Transcript) (report : Reports (F := F) (C := C) n) (slot : Fin (slots I f n)) : Prop :=
  ∃ index : Fin (indices n), ∃ y : Bits (d n),
    observation I f n i normal report slot = some (index,y) ∧
    y ∈ table I f n i normal t slot index ∧
    V19LoggedCandidates.first (table I f n i normal t) (fingerprint (d := d) n b) raw slot ≠ some index.val

def tagCount (raw : Raw (d := d) n (T := T) (padded := padded) (estimates := estimates) b)
    (t : Transcript) (report : Reports (F := F) (C := C) n) : ℝ≥0∞ :=
  ∑ slot : Fin (slots I f n), if tagMiss I f n i normal b raw t report slot then 1 else 0

@[simp] theorem tagCount_none (raw : Raw (d := d) n (T := T) (padded := padded) (estimates := estimates) b)
    (t : Transcript) :
    tagCount I f n i normal b raw (C := C) t none = 0 := by
  simp [tagCount,tagMiss,observation]

variable (R : PublicStop.Rule) (positive : 1 ≤ n)

/-- The sum of missed-ID indicators is bounded by the number of exact
missed tags in the same report. The finite reindexing costs no multiplicity. -/
theorem count_le (raw : Raw (d := d) n (T := T) (padded := padded) (estimates := estimates) b)
    (t : Transcript) (mask : Message) (report : Reports (F := F) (C := C) n)
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (valid : ∀ q, report = some q → Valid I f C R n i positive q)
    (extended : ∀ q, report = some q → ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    (∑ id : Sources I f n i normal,
      if V19SourceMiss.heavyMiss I f R n i normal positive
        (V19MaskCandidates.heavyLeaf I.wire f n normal i (slack n))
        (V19MaskCandidates.saved (sites := slots I f n) I.wire f n normal i (slack n)
          (fingerprint (d := d) n b) t raw) id.val report then (1 : ℝ≥0∞) else 0) ≤
      tagCount I f n i normal b raw t report := by
  let e := slotEquiv I f n i normal
  rw [← e.sum_comp]
  apply Finset.sum_le_sum
  intro c _
  split
  next missed =>
    rcases report with _ | q
    · obtain ⟨_,impossible,_⟩ := missed
      cases impossible
    · let entry := slotJob I f n i normal c
      have data : (jobs I f n i normal)[c.val]? = some (entry.1,entry.2) :=
        slotJob_at I f n i normal c
      have missed' : V19SourceMiss.heavyMiss I f R n i normal positive
          (V19MaskCandidates.heavyLeaf I.wire f n normal i (slack n))
          (V19MaskCandidates.saved (sites := slots I f n) I.wire f n normal i (slack n)
            (fingerprint (d := d) n b) t raw) entry.1 (some q) := missed
      obtain ⟨index,x,tag,image,fresh⟩ := heavyMiss_tagAt I f R n i normal positive (slack n)
        (fingerprint (d := d) n b) raw (valid q rfl) c data clock (extended q rfl) missed'
      have decoded : observation I f n i normal (some q) c = some (index,f n x) := by
        simp [observation,tag,entry]
      have tagged : tagMiss I f n i normal b raw t (some q) c := ⟨index,f n x,decoded,image,fresh⟩
      simpa only [ite_eq_left tagged] using (le_refl (1 : ℝ≥0∞))
  next _ => exact zero_le

/-- The pointwise count also bounds the expectation over the actual stopped
root and its fresh measured report, including abort outcomes. -/
theorem lookahead_count_le (D : V19PrivateStopping.Recording C)
    (L : V19InstrumentReflection.Implementation C) (negate : Bool)
    {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
    (plan : RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
    (raw : Raw (d := d) n (T := T) (padded := padded) (estimates := estimates) b)
    (t : Transcript) (mask : Message) (control : C.Control) (memory : D.Memory) (ρ : State C.memory)
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i) :
    let μ := V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask control memory ρ
    expect μ (fun outcome => ∑ id : Sources I f n i normal,
      if V19SourceMiss.heavyMiss I f R n i normal positive
        (V19MaskCandidates.heavyLeaf I.wire f n normal i (slack n))
        (V19MaskCandidates.saved (sites := slots I f n) I.wire f n normal i (slack n)
          (fingerprint (d := d) n b) t raw) id.val outcome.2 then (1 : ℝ≥0∞) else 0) ≤
      expect μ (fun outcome => tagCount I f n i normal b raw t outcome.2) := by
  dsimp only
  apply ENNReal.tsum_le_tsum
  rintro ⟨z,report⟩
  let μ := V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask control memory ρ
  by_cases live : (z,report) ∈ μ.support
  · apply mul_le_mul_of_nonneg_left _ zero_le
    apply count_le I f n i normal b R positive raw t mask report clock
    · rintro q rfl
      exact V19LookaheadWitness.successful I f D R n i normal L negate positive W plan t mask control memory ρ live
    · rintro q rfl
      exact V19SourceMiss.lookahead_prefix I f D R n i normal L negate positive W plan t mask control memory ρ live
  · have zero : μ (z,report) = 0 := by simpa only [PMF.mem_support_iff,not_not] using live
    rw [zero,zero_mul,zero_mul]

end
end OwfCommit.V19HeavyReportCount
