import OwfCommit.Commitment.SourceHiding
import OwfCommit.Extraction.TreeSourceExtraction
import OwfCommit.Recording.Coverage.SourceHeavy
import OwfCommit.Trees.NodeLabels
import OwfCommit.Binding.TriangularMean
import OwfCommit.Extraction.SecondPhaseRawCut
import OwfCommit.Recording.Coverage.TreeCandidates
import OwfCommit.Binding.SecondPhase.SecondJobGuard

/-! All checked second-phase outputs at a fixed light source are counted
by one label set chosen before the native triangular receiver rows. -/
namespace OwfCommit.SecondSourceCount

open NativeHonestTree NativeNodeHiding NativeSenderOpening HonestOpening InteractiveHashing
open ThresholdParameters CausalIH
open scoped Classical ENNReal

open private OwfCommit.SecondPhaseRawCut.light_numeric from OwfCommit.Extraction.SecondPhaseRawCut

noncomputable section

variable {n d : ℕ} (f : Bits n → Bits d) (t : Fin n) (normal : output n 0 < n)

abbrev spec := sourceSpec d (t.val+1) t.isLt normal true

private abbrev δ (n : ℕ) := TreeSourceExtraction.deficit n
private abbrev cutoff := t.val+1 + TreeSourceExtraction.heavySlack n

/-- Lightness is the strict real comparison complementary to the
operational heavy-image test. -/
def light (y : Bits d) : Prop := ¬ SourceHeavy.heavy f (cutoff t) y

theorem light_iff_real (y : Bits d) : light f t y ↔
    ((sourceFiber f y).card : ℝ) < (2 : ℝ)^n / 2^(cutoff t) := by
  unfold light SourceHeavy.heavy
  rw [not_le,HeavyTransfer.imageMass_eq_fiber]
  have fiber : (Finset.univ.filter fun x => f x = y) = sourceFiber f y := by
    ext x
    simp [sourceFiber,coverSet]
  rw [fiber]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,lt_div_iff₀ (by positivity)]

theorem light_iff_zpow (y : Bits d) : light f t y ↔
    ((sourceFiber f y).card : ℝ) < (2 : ℝ)^((n : ℤ) - (cutoff t : ℤ)) := by
  rw [light_iff_real,zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_natCast,zpow_natCast]

/-- The truncated exponent gives a valid integer upper bound. When the
real threshold is below one, the same strict comparison forces cardinality zero. -/
theorem light_card (y : Bits d) (small : light f t y) :
    (sourceFiber f y).card < 2^(n-(t.val+1)-(δ n + output n 0 + 2)) := by
  have realBound := (light_iff_real f t y).mp small
  have diff : n-(t.val+1)-(δ n + output n 0 + 2) = n-cutoff t := by
    unfold cutoff δ TreeSourceExtraction.heavySlack
    omega
  rw [diff]
  by_cases fit : cutoff t ≤ n
  · have ratio : (2 : ℝ)^n / 2^cutoff t = (2 : ℝ)^(n-cutoff t) := by
      have power : (2 : ℝ)^n = (2 : ℝ)^(n-cutoff t)*2^cutoff t := by
        rw [← pow_add,Nat.sub_add_cancel fit]
      rw [power,mul_div_cancel_right₀ _ (by positivity)]
    rw [ratio] at realBound
    exact_mod_cast realBound
  · have pow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.le_of_not_ge fit)
    have ratio : (2 : ℝ)^n / 2^cutoff t ≤ 1 := (div_le_one (by positivity)).mpr pow
    have empty : (sourceFiber f y).card < 1 := by exact_mod_cast realBound.trans_le ratio
    simpa [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge fit)] using empty

theorem fiber_empty_of_zero (y : Bits d) (small : light f t y)
    (zeroWidth : (spec (d := d) t normal).hashWidth = 0) : sourceFiber f y = ∅ :=
  SecondPhaseRawCut.light_fiber_empty (n := n) (t := t.val+1) (δ := δ n) (k := output n 0)
    (light_card f t y small) zeroWidth

/-- The actual full IH label consists of the typed native seed and hash
of a canonical padded preimage of the first-phase source value. -/
def labels (y : Bits d) : Finset (Bits ((spec (d := d) t normal).outputWidth + (spec (d := d) t normal).challenges)) :=
  NodeLabels.labels (spec (d := d) t normal) (sourceFiber f y) (pad (inputWidth n d))

theorem labelDensity_le (y : Bits d) : labelDensity (labels f t normal y) ≤
    ((sourceFiber f y).card : ℝ) / (2 : ℝ)^(spec (d := d) t normal).hashWidth := by
  let N := spec (d := d) t normal
  have widths : N.outputWidth + N.challenges = N.seedWidth + N.hashWidth := by
    have out := N.outputFit
    have hash := N.hashFit
    unfold NodeSpec.challenges NodeSpec.seedWidth
    omega
  have card : ((labels f t normal y).card : ℝ) ≤ ((sourceFiber f y).card : ℝ) * (2 : ℝ)^N.seedWidth := by
    exact_mod_cast NodeLabels.card_labels N (sourceFiber f y) (pad (inputWidth n d))
  have denom : (2 : ℝ)^(N.outputWidth+N.challenges) = (2 : ℝ)^N.seedWidth*2^N.hashWidth := by
    rw [← pow_add,widths]
  change ((labels f t normal y).card : ℝ) / (2 : ℝ)^(N.outputWidth+N.challenges) ≤ _
  rw [denom]
  calc
    _ ≤ ((sourceFiber f y).card : ℝ) * (2 : ℝ)^N.seedWidth / ((2 : ℝ)^N.seedWidth * 2^N.hashWidth) :=
      div_le_div_of_nonneg_right card (by positivity)
    _ = _ := by change _ = ((sourceFiber f y).card : ℝ) / (2 : ℝ)^N.hashWidth; field_simp

/-- Count exactly the source indices for which the public triangular
transcript gives one of the fixed seed/label pairs. -/
def outputs (y : Bits d)
    (τ : PublicTranscript (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth) :
    Finset (Bits (spec (d := d) t normal).outputWidth) :=
  Finset.univ.filter fun z => lookup τ z ∈ labels f t normal y

theorem outputs_empty_of_zero (y : Bits d) (small : light f t y)
    (zeroWidth : (spec (d := d) t normal).hashWidth = 0)
    (τ : PublicTranscript (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth) :
    outputs f t normal y τ = ∅ := by
  unfold outputs labels
  rw [fiber_empty_of_zero f t normal y small zeroWidth]
  simp [NodeLabels.labels,NodeLabels.inputs]

theorem mem_outputs_iff (H : Primitives) (node : NodePrimitives H) (y : Bits d)
    (τ : PublicTranscript (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth)
    (z : Bits (spec (d := d) t normal).outputWidth) :
    z ∈ outputs f t normal y τ ↔ ∃ x : Bits n, f x = y ∧
      ∃ seed : Bits (spec (d := d) t normal).seedWidth,
        verifyWireLabel (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth (encodeFrom 0 τ)
          (List.ofFn z) (List.ofFn seed ++ H.nodeHash (spec (d := d) t normal).hashWidth
            (List.ofFn seed) (pad (inputWidth n d) x)) = true := by
  simp only [outputs,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [labels,NodeLabels.lookup_mem_iff _ _ _ H node]
  have width (x : Bits n) : (pad (inputWidth n d) x).length = (spec (d := d) t normal).inputWidth :=
    pad_width (Nat.le_max_left n d) x
  simp [sourceFiber,coverSet,width]

private theorem padded_preimage (positive : 0 < n) (y : Bits d) (opened : Message)
    (image : ThresholdParameters.image f opened = pad (inputWidth n d) y) :
    ∃ x : Bits n, opened = pad (inputWidth n d) x ∧ f x = y := by
  have nonempty : pad (inputWidth n d) y ≠ [] := by
    intro empty
    have size : (pad (inputWidth n d) y).length = inputWidth n d := pad_width (Nat.le_max_right n d) y
    rw [empty,List.length_nil] at size
    unfold inputWidth at size
    omega
  cases found : decodeBits n (opened.take n) with
  | none => exact (nonempty (by simpa [ThresholdParameters.image,found] using image.symm)).elim
  | some x =>
    by_cases canonical : pad (inputWidth n d) x = opened
    · refine ⟨x,canonical.symm,?_⟩
      rw [← canonical,image_pad] at image
      have bits : some (SourceHiding.paddedValue n d (f x)) = some (SourceHiding.paddedValue n d y) :=
        (SourceHiding.decodeBits_pad (Nat.le_max_right n d) (f x)).symm.trans
          ((congrArg (decodeBits (inputWidth n d)) image).trans
            (SourceHiding.decodeBits_pad (Nat.le_max_right n d) y))
      exact (SourceHiding.paddedValue n d).injective (Option.some.inj bits)
    · exact (nonempty (by simpa [ThresholdParameters.image,found,canonical] using image.symm)).elim

/-- A checked leaf opening supplies a genuine preimage and its full native
label. Its index must be among the counted second-phase outputs. -/
theorem checked_mem (H : Primitives) (node : NodePrimitives H)
    (image : H.image = ThresholdParameters.image f) (lookupWire : H.ihLabel = NativeTreeProtocol.lookup)
    (y : Bits d) (first second : NodeRecord) (opened : Message)
    (τ : PublicTranscript (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth)
    (checked : (spec (d := d) t normal).validRecord second = true)
    (wire : decodeFrom (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth 0 second.transcript = some τ)
    (verified : (Tree.leaf first second (pad (inputWidth n d) y) opened).verify H = true) :
    ∃ z ∈ outputs f t normal y τ, List.ofFn z = second.index := by
  have ⟨labelsOK,same⟩ := Bool.and_eq_true_iff.mp verified
  have good := (Bool.and_eq_true_iff.mp labelsOK).2
  have imageEq := beq_iff_eq.mp same
  rw [image] at imageEq
  obtain ⟨x,rfl,hx⟩ := padded_preimage f (Nat.zero_lt_of_lt t.isLt) y opened imageEq
  obtain ⟨z,seed,index,_,matchLabel⟩ := TreeCandidates.record_label H lookupWire (spec (d := d) t normal)
    second (pad (inputWidth n d) x) checked good
  have sameLookup : wireLookup (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth
      second.transcript (List.ofFn z) = some (List.ofFn (lookup τ z)) := by simp [wireLookup,wire]
  have checkedWire : verifyWireLabel (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth
      (encodeFrom 0 τ) (List.ofFn z) (List.ofFn seed ++ H.nodeHash (spec (d := d) t normal).hashWidth
        (List.ofFn seed) (pad (inputWidth n d) x)) = true := by
    simpa only [verifyWireLabel,sameLookup,wireLookup_encode] using matchLabel
  exact ⟨z,(mem_outputs_iff f t normal H node y τ z).mpr ⟨x,hx,seed,checkedWire⟩,index⟩

/-- Read all admitted second-phase indices from a sender-first local wire. -/
def words (y : Bits d) (wire : Transcript) : Finset Message :=
  let N := spec (d := d) t normal
  match (TreeCandidates.compress wire).bind (decodeFrom N.challenges N.outputWidth 0) with
  | none => ∅
  | some τ => (outputs f t normal y τ).image List.ofFn

@[simp] theorem words_exchanges (y : Bits d)
    (τ : PublicTranscript (spec (d := d) t normal).challenges (spec (d := d) t normal).outputWidth) :
    words f t normal y (exchanges 0 τ) = (outputs f t normal y τ).image List.ofFn := by
  rw [← expand_ih,words,TreeCandidates.compress_expand,Option.bind_some,decodeFrom_encodeFrom]

theorem words_empty_of_zero (y : Bits d) (small : light f t y)
    (zeroWidth : (spec (d := d) t normal).hashWidth = 0) (wire : Transcript) :
    words f t normal y wire = ∅ := by
  dsimp only [words]
  split <;> simp [outputs_empty_of_zero f t normal y small zeroWidth]

theorem checked_word_mem (H : Primitives) (node : NodePrimitives H)
    (image : H.image = ThresholdParameters.image f) (lookupWire : H.ihLabel = NativeTreeProtocol.lookup)
    (y : Bits d) (first second : NodeRecord) (opened : Message)
    (checked : (spec (d := d) t normal).validRecord second = true)
    (verified : (Tree.leaf first second (pad (inputWidth n d) y) opened).verify H = true) :
    second.index ∈ words f t normal y (expand second.transcript) := by
  obtain ⟨_,_,_,τ,decoded⟩ := (spec (d := d) t normal).checked_record_fields second checked
  obtain ⟨z,mem,index⟩ := checked_mem f t normal H node image lookupWire y first second opened τ checked decoded verified
  rw [words,TreeCandidates.compress_expand,Option.bind_some,decoded]
  exact Finset.mem_image.mpr ⟨z,mem,index⟩

private theorem light_mean_bound (y : Bits d) (small : light f t y) :
    hnorvMean (labels f t normal y) ≤ ENNReal.ofReal (24+1/2) := by
  unfold hnorvMean
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left (labelDensity_le f t normal y) (by positivity)).trans ?_
  rw [← mul_div_assoc,mul_div_right_comm]
  exact OwfCommit.SecondPhaseRawCut.light_numeric (n := n) (t := t.val+1) (δ := δ n) (k := output n 0)
    (light_card f t y small)

/-- The actual fresh triangular row replay at this source, on any fixed
entry transcript and conditional sender/reference state, has mean below 25. -/
theorem wire_mean_lt (y : Bits d) (small : light f t y)
    (C : Circuit) (live : Transcript → Bool) (j : ℕ) (state : WireState C) :
    let N := spec (d := d) t normal
    expect ((NativeTape.Reader.rowTape N.challenges N.outputWidth).law.bind fun rows =>
      wireReplay C live N.challenges N.outputWidth 0 j rows state)
        (score fun τ => ((outputs f t normal y τ).card : ℝ≥0∞)) < 25 := by
  dsimp only
  let N := spec (d := d) t normal
  have law : (wireSender C live j).run N.challenges N.outputWidth 0 state =
      (NativeIHSource.uniformRows N.outputWidth N.challenges).bind
        (fun rows => wireReplay C live N.challenges N.outputWidth 0 j rows state) := by
    simpa only [Nat.mul_zero,Nat.add_zero] using wireSender_run C live j N.challenges N.outputWidth 0 state
  rw [NativeTape.Reader.rowTape_law,← law]
  let Γ := labels f t normal y
  have mean := run_le_deterministic (wireSender C live j) N.challenges N.outputWidth 0 state (meanReward Γ)
  refine lt_of_le_of_lt (mean.trans ((TriangularMean.mean Γ _).trans (light_mean_bound f t normal y small))) ?_
  norm_num

/-- Read the count from the actual public continuation produced by the
sender's two measured actions at each fresh pivot. Abort scores zero. -/
theorem wire_words_mean_lt (y : Bits d) (small : light f t y)
    (C : Circuit) (live : Transcript → Bool) (j : ℕ) (state : WireState C) (atClock : state.1.length = j) :
    let N := spec (d := d) t normal
    expect ((NativeTape.Reader.rowTape N.challenges N.outputWidth).law.bind fun rows =>
      wireReplay C live N.challenges N.outputWidth 0 j rows state)
        (fun o => o.elim 0 fun x => ((words f t normal y (x.2.1.drop j)).card : ℝ≥0∞)) < 25 := by
  let N := spec (d := d) t normal
  let replay := fun rows => wireReplay C live N.challenges N.outputWidth 0 j rows state
  let μ := (NativeTape.Reader.rowTape N.challenges N.outputWidth).law.bind replay
  have equal : expect μ (fun o => o.elim 0 fun x => ((words f t normal y (x.2.1.drop j)).card : ℝ≥0∞)) =
      expect μ (score fun τ => ((outputs f t normal y τ).card : ℝ≥0∞)) := by
    unfold expect
    apply tsum_congr
    intro o
    by_cases seen : o ∈ μ.support
    · rcases o with _ | ⟨τ,post⟩
      · rfl
      · obtain ⟨rows,_,completed⟩ := (PMF.mem_support_bind_iff (NativeTape.Reader.rowTape N.challenges N.outputWidth).law
          replay _).mp seen
        have history := wireReplay_history C live completed
        have localWire : post.1.drop j = exchanges 0 τ := by rw [history,← atClock,List.drop_left]
        simp only [Option.elim_some,score,localWire,words_exchanges,Finset.card_image_of_injective _ List.ofFn_injective]
    · have zero := (PMF.apply_eq_zero_iff μ o).mpr seen
      simp [zero]
  change expect μ _ < 25
  rw [equal]
  exact wire_mean_lt f t normal y small C live j state

section Grid

variable {F : NativeTargetHash.Family} {dim : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (family : FunctionFamily dim)
  (n : ℕ) (ready : (ProtocolGrid.schedule K family).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K family).copies.count n))

private abbrev fit := (ProtocolGrid.normal_iff K family n).mp ready

abbrev bucket := (ProtocolGrid.thresholdAt K family n (fit K family n ready)
  ((ProtocolGrid.schedule K family).copies.pair n i).1).1

include ready i in
private theorem actualPrimitives : (ProtocolGrid.schedule K family).primitives n =
    NativeTreeProtocol.primitives (ThresholdParameters.image (family n)) (K.target n) ToeplitzMask.bitHash :=
  ProtocolGrid.threshold_induction K family n (fit K family n ready) ((ProtocolGrid.schedule K family).copies.pair n i).1
    ((ProtocolGrid.schedule K family).copies.pair n i).2
    (fun _ H _ _ _ _ _ _ => H = NativeTreeProtocol.primitives (ThresholdParameters.image (family n))
      (K.target n) ToeplitzMask.bitHash) (fun _ => rfl)

/-- The native checked verifier uses exactly the source label relation,
with the actual bucket and second-phase spec of this copy. -/
theorem checked_grid_mem (y : Bits (dim n)) (first second : NodeRecord) (opened : Message)
    (checked : (spec (d := dim n) (bucket K family n ready i) (fit K family n ready)).validRecord second = true)
    (verified : (Tree.leaf first second (pad (inputWidth n (dim n)) y) opened).verify
      ((ProtocolGrid.schedule K family).primitives n) = true) :
    second.index ∈ words (family n) (bucket K family n ready i) (fit K family n ready) y (expand second.transcript) := by
  rw [actualPrimitives K family n ready i] at verified
  exact checked_word_mem _ _ _ _ (NativeTreeProtocol.nodePrimitives _ _ _) rfl rfl _ _ _ _ checked verified

open NativeTape.Reader NativeTreeProtocol PrivateStopping GuardedJobIH

/-- Uniform after each reached source entry on branch two. The physical
guarded job delivers the fresh native rows and measures the same sender
with its actual transcript, control and private posterior. -/
theorem source_job_mean_lt {C : Circuit} (D : Recording C) (prior later : Jobs) (id : ℕ)
    (partition : secondOrder (SourceCompletion.shape K family n ready i) =
      prior ++ (id,spec (d := dim n) (bucket K family n ready i) (fit K family n ready)) :: later)
    (y : Bits (dim n)) (small : light (family n) (bucket K family n ready i) y)
    (p : Row D) (chosen : (p.transcript[SecondJobGuard.branchIndex K family n i]?).map Prod.snd = some [true])
    (atClock : p.transcript.length = SecondJobGuard.start K family n i prior) :
    let N := spec (d := dim n) (bucket K family n ready i) (fit K family n ready)
    let j := SecondJobGuard.start K family n i prior
    expect (ParentCountingLaw.freshRows D (ExchangeGrammar.rule K family) n N.challenges N.outputWidth 0 j (some p))
      (fun o => o.elim 0 fun q => ((words (family n) (bucket K family n ready i) (fit K family n ready)
        y (q.transcript.drop j)).card : ℝ≥0∞)) < 25 := by
  let N := spec (d := dim n) (bucket K family n ready i) (fit K family n ready)
  let j := SecondJobGuard.start K family n i prior
  let R := ExchangeGrammar.rule K family
  let replay := fun rows => wireReplay C (R.valid n) N.challenges N.outputWidth 0 j rows (wireState D p)
  let μ := (rowTape N.challenges N.outputWidth).law.bind replay
  have law : ParentCountingLaw.freshRows D R n N.challenges N.outputWidth 0 j (some p) =
      μ.map (Option.map fun out => putMemory D p.memory out.2) := by
    rw [← ParentCountingLaw.freshRows_eq]
    simp only [μ,rowTape_law,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext coins
    apply OwfCommit.GuardedJobIH.drive_replay_from D R n N.challenges N.outputWidth 0 j coins
      (wireState D p) p.memory atClock
    intro a early answer t msg extended time allowed
    obtain ⟨tail,rfl⟩ := extended
    have old : SecondJobGuard.branchIndex K family n i < p.transcript.length := by
      rw [atClock]
      unfold SecondJobGuard.branchIndex SecondJobGuard.start
      omega
    have branch : (((wireState D p).1 ++ tail)[SecondJobGuard.branchIndex K family n i]?).map Prod.snd = some [true] := by
      change ((p.transcript ++ tail)[SecondJobGuard.branchIndex K family n i]?).map Prod.snd = _
      rwa [List.getElem?_append_left old]
    rwa [← SecondJobGuard.senderOK K family n ready i prior later id N partition a early answer _ msg branch time]
  change expect (ParentCountingLaw.freshRows D R n N.challenges N.outputWidth 0 j (some p)) _ < 25
  rw [law,expect_map]
  have same : (fun x : Option (PublicTranscript N.challenges N.outputWidth × WireState C) =>
      (x.map (fun out => putMemory D p.memory out.2)).elim 0 (fun q =>
        ((words (family n) (bucket K family n ready i) (fit K family n ready) y (q.transcript.drop j)).card : ℝ≥0∞))) =
      (fun o => o.elim 0 fun x => ((words (family n) (bucket K family n ready i) (fit K family n ready)
        y (x.2.1.drop j)).card : ℝ≥0∞)) := by
    funext x
    cases x <;> rfl
  rw [same]
  exact wire_words_mean_lt _ _ _ y small C (R.valid n) j (wireState D p) atClock

end Grid

end
end OwfCommit.SecondSourceCount
