import OwfCommit.Extraction.SourceTerminal
import OwfCommit.Recording.HeavySources.SourceContinuation

/-! The selected native source wire determines the target of a checked
reflected return. The heavy-image change of measure then applies to the
original function, with the same public copy and source schedule. -/
namespace OwfCommit.HeavySourceInversion

open NativeSenderOpening NativeHonestTree NativeTape.Reader HonestOpening TwoPhaseCommitment
open InteractiveHashing SampledWitness PublicHashKey TreeSourceExtraction
open scoped Classical
noncomputable section

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev normalWidth := (ProtocolGrid.normal_iff I.wire f n).mp normal
private abbrev layout (i : Fin ((A I f).copies.count n)) := SourceCompletion.shape I.wire f n normal i
private abbrev jobs (i : Fin ((A I f).copies.count n)) := firstSources (layout I f n normal i)

/-- The public index chooses a copy and a genuine chronological source
slot in that copy before a target or challenge is drawn. -/
structure Slot where
  copy : Fin ((A I f).copies.count n)
  position : Fin (jobs I f n normal copy).length

variable {I f n normal}

def Slot.job (s : Slot I f n normal) : ℕ × NodeSpec :=
  (jobs I f n normal s.copy).get s.position

def Slot.bucket (s : Slot I f n normal) : Fin n :=
  (ProtocolGrid.thresholdAt I.wire f n (normalWidth I f n normal) ((A I f).copies.pair n s.copy).1).1

open private OwfCommit.ProtectedMiss.regular_spec from OwfCommit.Recording.Coverage.ProtectedMiss in
theorem Slot.source_spec (s : Slot I f n normal) :
    s.job.2 = ThresholdParameters.sourceSpec (d n) (s.bucket.val+1) s.bucket.isLt
      (normalWidth I f n normal) false := by
  have member : s.job ∈ jobs I f n normal s.copy := List.get_mem ..
  obtain ⟨l,atChild,inChild⟩ := List.mem_flatten.mp member
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp atChild
  exact OwfCommit.ProtectedMiss.regular_spec _ _ _ inChild

/-- A terminal output retains the protected prefix and the original
classical witness coordinate. -/
structure Return (C : Circuit) (width : ℕ) where
  protectedTranscript : Transcript
  report : Report C width

variable {C : Circuit}

def Slot.protectedWire (s : Slot I f n normal) (t : Transcript) : Option Transcript :=
  TreeCandidates.nodeWire (layout I f n normal s.copy)
    (MaskCandidates.sourceWire I.wire f n normal s.copy t) s.job.1

def Slot.tag (s : Slot I f n normal) (q : Report C (F.width n)) :=
  HeavySourceContinuation.tagAt I f n s.copy normal s.position.val q

def Slot.lookup (s : Slot I f n normal) (t : Transcript) (z : Fin (2^ThresholdParameters.output n 0)) :
    Option Message :=
  (s.protectedWire t).bind fun τ =>
    wireLookup s.job.2.challenges s.job.2.outputWidth τ
      (List.ofFn ((PermutationDecoder.binary (ThresholdParameters.output n 0)).symm z))

variable {contexts seeds range : ℕ} (pick : Fin contexts → Slot I f n normal)
  (law : PMF (Fin contexts)) (fp : NativeSourceInversion.Fingerprints (d n) range)
  (registers : Fin seeds ≃ Fin fp.experiment.seeds)

private abbrev cut := fun a => (pick a).bucket
private abbrev scheduleAt := TreeSourceExtraction.schedule (d := d n) (cut pick) law
private abbrev G := format (cut pick) law (f n) (normalWidth I f n normal) fp registers
private abbrev targetAt := target (cut pick) law (f n) (normalWidth I f n normal) fp registers

/-- At every selected copy and leaf, the sampled seed and tag make a
uniform binary IH target of the actual common source width. -/
theorem target_uniform (a : Fin contexts) :
    ((PMF.uniformOfFintype ((scheduleAt pick law).Seed a)).bind fun seed =>
      (PMF.uniformOfFintype ((scheduleAt pick law).Tag a)).map fun tag =>
        targetAt pick law fp registers ⟨a,seed,tag⟩) =
      PMF.uniformOfFintype (Bits (labelWidth n (d n))) :=
  target_law (cut pick) law (f n) (normalWidth I f n normal) fp registers a

/-- The inversion analysis and protected source log use the same heavy
cutoff for the selected copy, on the original image type. -/
theorem heavy_iff_native (a : Fin contexts) (y : Bits (d n)) :
    (scheduleAt pick law).heavy (f n) a y ↔
      SourceHeavy.heavy (f n)
        (MaskCandidates.cut I.wire f n normal (pick a).copy (heavySlack n)) y :=
  Iff.rfl

/-- Parse the selected preimage bits and verify the full target using the
unchanged local source transcript. Every failed check is an ordinary abort. -/
def read (v : (scheduleAt pick law).Context) (out : Return C (F.width n)) : Option (Bits n) := do
  let s := pick v.1
  let p ← s.tag out.report
  if p.id = s.job.1 ∧
      s.lookup out.protectedTranscript p.index = some (List.ofFn (targetAt pick law fp registers v)) ∧
      (scheduleAt pick law).label v.1 v.2.1 (f n p.preimage) = v.2.2 then some p.preimage
  else none

/-- A returned preimage opens the actual protected source target and has
its native, unpadded image. -/
theorem read_tag {v : (scheduleAt pick law).Context} {out : Return C (F.width n)} {x : Bits n}
    (returned : read pick law fp registers v out = some x) :
    (scheduleAt pick law).label v.1 v.2.1 (f n x) = v.2.2 := by
  dsimp only [read] at returned
  cases packet : (pick v.1).tag out.report with
  | none => simp [packet] at returned
  | some p =>
    rw [packet] at returned
    change (if p.id = (pick v.1).job.1 ∧
        (pick v.1).lookup out.protectedTranscript p.index =
          some (List.ofFn (targetAt pick law fp registers v)) ∧
        (scheduleAt pick law).label v.1 v.2.1 (f n p.preimage) = v.2.2
      then some p.preimage else none) = some x at returned
    split at returned
    · rename_i checked
      obtain rfl := Option.some.inj returned
      exact checked.2.2
    · contradiction

/-- Whenever the real reflected output opens the requested protected
label, verification passes and returns that slot's original preimage. -/
theorem read_checked (R : PublicStop.Rule) (positive : 1 ≤ n)
    (v : (scheduleAt pick law).Context) (out : Return C (F.width n))
    (valid : Valid I f C R n (pick v.1).copy positive out.report)
    {mask : Message}
    (clock : out.protectedTranscript.length = PreKeyExecution.boundary (A I f) n (pick v.1).copy)
    (earlier : ∃ key, (out.protectedTranscript ++ [(mask,key)]) <+: out.report.transcript) :
    ∃ (p : HeavySourceContinuation.Tag n),
      (pick v.1).tag out.report = some p ∧
      ((pick v.1).lookup out.protectedTranscript p.index =
        some (List.ofFn (targetAt pick law fp registers v)) →
        read pick law fp registers v out = some p.preimage) := by
  let s := pick v.1
  let N := source (d := d n) (cut pick) (normalWidth I f n normal) v.1
  have spec : s.job.2 = N := s.source_spec
  have slot : (jobs I f n normal s.copy)[s.position.val]? = some (s.job.1,N) := by
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨s.position.isLt,?_⟩
    change s.job = (s.job.1,N)
    exact Prod.ext rfl spec
  obtain ⟨z,x,r,tag,index,recorded,checked,wire⟩ :=
    HeavySourceContinuation.tagAt_checked I f R n s.copy normal positive valid slot clock earlier
  let bitIndex := PermutationDecoder.binary (ThresholdParameters.output n 0) z
  refine ⟨⟨s.job.1,bitIndex,x⟩,tag,?_⟩
  intro targetMatch
  obtain ⟨j,h,jWire,_,verified⟩ := TreeCandidates.record_label ((A I f).primitives n)
    (TreeCandidates.lookup_native I.wire f n normal s.copy) N r _ recorded checked
  rw [ProtectedMiss.native_hash I f n s.copy normal,jWire,index] at verified
  have actual := beq_iff_eq.mp verified
  let original := SourceHiding.paddedImage (f n) x
  have pad : List.ofFn original = ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) (f n x) := by
    have word := (List.ofFn_congr (ThresholdParameters.pad_width (Nat.le_max_right n (d n)) (f n x))
      (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) (f n x)).get).symm
    exact word.trans (List.ofFn_get _)
  have hash := (NativeTreeProtocol.nodePrimitives (fun _ => []) (fun _ _ => []) (fun _ _ => false)).hash
    N h original
  change NativeTreeProtocol.nodeHash N.hashWidth (List.ofFn h) (List.ofFn original) = _ at hash
  rw [pad] at hash
  rw [hash] at actual
  have actualLabel : wireLookup N.challenges N.outputWidth r.transcript (List.ofFn z) =
      some (List.ofFn (N.label original h)) :=
    actual.trans (congrArg some (N.label_wire original h).symm)
  let G' := G pick law fp registers
  let width := seedWidth_eq (d := d n) (cut pick) (normalWidth I f n normal) v.1
  let seed : G'.Seed v.1 := h ∘ Fin.cast width
  have roundtrip : seed ∘ Fin.cast width.symm = h := by
    funext b
    exact congrArg h (Fin.ext rfl)
  have label := label_wire (cut pick) law (f n) (normalWidth I f n normal) fp registers v.1 seed (f n x)
  change List.ofFn (G'.label v.1 seed (f n x)) =
    List.ofFn (N.label original (seed ∘ Fin.cast width.symm)) at label
  rw [roundtrip] at label
  have actualTarget : s.lookup out.protectedTranscript bitIndex =
      some (List.ofFn (G'.label v.1 seed (f n x))) := by
    have protects : s.protectedWire out.protectedTranscript = some r.transcript := wire
    rw [Slot.lookup,protects,Option.bind_some,show
      (PermutationDecoder.binary (ThresholdParameters.output n 0)).symm bitIndex = z from Equiv.symm_apply_apply ..,spec,
      label]
    exact actualLabel
  have equal := List.ofFn_injective (Option.some.inj (actualTarget.symm.trans targetMatch))
  have sameSeed : seed = v.2.1 := (G'.labelSeed_label v.1 seed (f n x)).symm.trans
    ((congrArg (G'.labelSeed v.1) equal).trans (targetSeed (cut pick) law (f n) _ fp registers v))
  have sameTag : G'.hash v.1 seed (f n x) = v.2.2 := (G'.labelTag_label v.1 seed (f n x)).symm.trans
    ((congrArg (G'.labelTag v.1) equal).trans (targetTag (cut pick) law (f n) _ fp registers v))
  have expected : (scheduleAt pick law).label v.1 v.2.1 (f n x) = v.2.2 := sameSeed ▸ sameTag
  have tag_eq : s.tag out.report = some ⟨s.job.1,bitIndex,x⟩ := tag
  dsimp only [read]
  rw [tag_eq]
  change (if s.job.1 = s.job.1 ∧ s.lookup out.protectedTranscript bitIndex =
        some (List.ofFn (targetAt pick law fp registers v)) ∧
      (scheduleAt pick law).label v.1 v.2.1 (f n x) = v.2.2 then some x else none) = some x
  rw [ite_eq_left ⟨rfl,targetMatch,expected⟩]

/-- The conditional extractor is given the binary target only. Its
transcript and witness are decoded by the native checks above. -/
def transfer (extractor : (a : Fin contexts) → Bits (labelWidth n (d n)) →
    PMF (Option (Return C (F.width n)))) : HeavyTransfer (f n) (bucketBound n) where
  contexts := contexts
  contextLaw := law
  seedWidth := (scheduleAt pick law).seedWidth
  t := (scheduleAt pick law).t
  delta₁ := (scheduleAt pick law).delta₁
  delta₃ := (scheduleAt pick law).delta₃
  budget := (scheduleAt pick law).budget
  label := (scheduleAt pick law).label
  extract a s tag :=
    (extractor a (targetAt pick law fp registers ⟨a,s,tag⟩)).map
      (fun out => out.bind (read pick law fp registers ⟨a,s,tag⟩))

open private OwfCommit.HeavyTransfer.bind_toReal from OwfCommit.Extraction.HeavyTransfer

variable (extractor : (a : Fin contexts) → Bits (labelWidth n (d n)) →
  PMF (Option (Return C (F.width n))))

private abbrev transferAt := transfer pick law fp registers extractor

private theorem extracted_tag (a : Fin contexts) (s : (transferAt pick law fp registers extractor).Seed a)
    (tag : (transferAt pick law fp registers extractor).Tag a) {x : Bits n}
    (live : some x ∈ ((transferAt pick law fp registers extractor).extract a s tag).support) :
    (transferAt pick law fp registers extractor).label a s (f n x) = tag := by
  obtain ⟨out,_,produced⟩ := (PMF.mem_support_map_iff _ _ _).mp live
  cases out with
  | none => cases produced
  | some out => exact read_tag pick law fp registers (v := ⟨a,s,tag⟩) (out := out) produced

/-- The real target law first samples the public choice and then a uniform
seed and tag. A heavy return is scored only after native decoding, and
discarded records and prefix failures remain in the probability space. -/
def heavyProbability : ℝ :=
  let T := transferAt pick law fp registers extractor
  ((law.bind fun a =>
      (PMF.uniformOfFintype (T.Seed a)).bind fun s =>
        (PMF.uniformOfFintype (T.Tag a)).bind fun tag =>
          (T.extract a s tag).map fun
            | none => false
            | some x => decide (T.Heavy a (f n x))) true).toReal

private theorem heavy_atom (μ : PMF (Option (Bits n))) (test : Bits n → Prop) :
    ((μ.map fun | none => false | some x => decide (test x)) true).toReal =
      ∑ x, if test x then (μ (some x)).toReal else 0 := by
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · rw [Fintype.sum_option]
    simp [apply_ite ENNReal.toReal]
  · intro x _
    split_ifs
    · exact μ.apply_ne_top x
    · simp

theorem heavyProbability_eq :
    heavyProbability pick law fp registers extractor =
      (transferAt pick law fp registers extractor).uniformHeavyMass := by
  let T := transferAt pick law fp registers extractor
  unfold heavyProbability HeavyTransfer.uniformHeavyMass HeavyTransfer.publicAverage HeavyTransfer.uniformGiven
  dsimp only
  simp only [OwfCommit.HeavyTransfer.bind_toReal,heavy_atom]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc]
  apply congrArg (fun x : ℝ => (T.contextLaw a).toReal *
    ((PMF.uniformOfFintype (T.Seed a)) s).toReal * x)
  refine Finset.sum_congr rfl fun tag _ => ?_
  apply congrArg (fun x : ℝ => ((PMF.uniformOfFintype (T.Tag a)) tag).toReal * x)
  let value := fun (x : Bits n) => (T.extract a s tag (some x)).toReal
  let H := fun y => T.Heavy a y ∧ T.label a s y = tag
  change (∑ x, if T.Heavy a (f n x) then value x else 0) =
    ∑ y, if H y then ∑ x, if f n x = y then value x else 0 else 0
  calc
    _ = ∑ x, if H (f n x) then value x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases matched : T.label a s (f n x) = tag
      · simp [H,matched]
      · have dead : T.extract a s tag (some x) = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr fun hx => matched (extracted_tag pick law fp registers extractor a s tag hx)
        simp [H,matched,value,dead]
    _ = ∑ x, ∑ y, if H y then if f n x = y then value x else 0 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (f n x)]
      · simp
      · intro y _ other
        simp [Ne.symm other]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : H y <;> simp [hy]

/-- The exact return mass of the verified uniform-target source extractor
transfers to inversion of the original function at the same length. -/
theorem inverse_success
    (run : InverterLaw d) (implemented : run n = (transfer pick law fp registers extractor).inverterLaw) :
    heavyProbability pick law fp registers extractor / bucketBound n ≤
      (inversionProbability f run n).toReal := by
  rw [heavyProbability_eq, ← (transfer pick law fp registers extractor).challengeSuccess_eq_inversionProbability run implemented]
  exact (transfer pick law fp registers extractor).change_of_measure (by unfold bucketBound; positivity)

end
end OwfCommit.HeavySourceInversion
