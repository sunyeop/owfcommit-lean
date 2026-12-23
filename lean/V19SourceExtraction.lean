import NativeExtraction
import NativeToeplitz
import V19SourceHiding

/-! The source extractor uses the actual v19 first-phase label and independent
Toeplitz fingerprint bits, while its image challenge retains the OWF's type. -/
namespace OwfCommit.V19SourceExtraction

open NativeSourceInversion NativeIHSource NativeHonestTree V19Parameters InteractiveHashing
open scoped Classical ENNReal
noncomputable section

def fingerprintBits (d b : ℕ) : ℕ := d+2*b

/-- A two-universal fingerprint sampled with a uniform, fixed-width bit tape. -/
def fingerprints (d b : ℕ) : Fingerprints d (2^b) where
  value := PermutationDecoder.binary d
  experiment := {
    values := 2^d
    seeds := 2^fingerprintBits d b
    seedMass _ := 1 / (2 : ℝ)^fingerprintBits d b
    nonneg _ := by positivity
    normalized := by simp [div_eq_mul_inv]
    hash g y := PermutationDecoder.binary b
      (matrixHash ((PermutationDecoder.binary (fingerprintBits d b)).symm g)
        ((PermutationDecoder.binary d).symm y))
    universal y z distinct := by
      classical
      let e := PermutationDecoder.binary (fingerprintBits d b)
      let value := PermutationDecoder.binary d
      let x := value.symm y
      let x' := value.symm z
      have different : x ≠ x' := fun h => distinct (value.symm.injective h)
      let hit (g : Fin (2^fingerprintBits d b)) : ℝ :=
        if PermutationDecoder.binary b (matrixHash (e.symm g) x) =
           PermutationDecoder.binary b (matrixHash (e.symm g) x') then
          1 / (2 : ℝ)^fingerprintBits d b else 0
      change (∑ g, hit g) ≤ 1 / ((2^b : ℕ) : ℝ)
      rw [← e.sum_comp hit]
      simp only [hit, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
      let raw (s : Bits (fingerprintBits d b)) : ℝ :=
        if (matrixHash s x : Bits b) = matrixHash s x' then 1 else 0
      have exactCount := NativeToeplitz.uniformCollisions (u := d) (a := b) (s := fingerprintBits d b)
        (fun _ => Nat.sub_le _ _) x x' different
      have count : (∑ s, raw s) =
          (Fintype.card (Bits (fingerprintBits d b)) : ℝ) / Fintype.card (Bits b) := by
        rw [← exactCount]
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : (matrixHash s x : Bits b) = matrixHash s x' <;> simp [raw,h]
      calc
        _ = (∑ s, raw s) / (2 : ℝ)^fingerprintBits d b := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : (matrixHash s x : Bits b) = matrixHash s x' <;> simp [raw, h]
        _ = 1 / ((2^b : ℕ) : ℝ) := by
          rw [count]
          push_cast
          simp [Bits]
          rw [div_right_comm, div_self (by positivity), one_div]
        _ ≤ _ := le_rfl }

@[simp] theorem fingerprint_apply (d b : ℕ) (g : Fin (2^fingerprintBits d b)) (y : Bits d) :
    (fingerprints d b).experiment.hash g ((fingerprints d b).value y) =
      PermutationDecoder.binary b (matrixHash ((PermutationDecoder.binary (fingerprintBits d b)).symm g) y) := by
  change PermutationDecoder.binary b (matrixHash ((PermutationDecoder.binary (fingerprintBits d b)).symm g)
    ((PermutationDecoder.binary d).symm (PermutationDecoder.binary d y))) = _
  rw [Equiv.symm_apply_apply]

theorem fingerprint_seed_mass (d b : ℕ) (g : Fin (2^fingerprintBits d b)) :
    (fingerprints d b).experiment.seedMass g =
      ((PMF.uniformOfFintype (Fin (2^fingerprintBits d b))) g).toReal := by
  simp [fingerprints, PMF.uniformOfFintype_apply, one_div]

/-- The private output width and the number of IH pivots are common to all source contexts. -/
abbrev pivots (n d : ℕ) : ℕ := 7*inputWidth n d - output n 0
abbrev labelWidth (n d : ℕ) : ℕ := output n 0 + pivots n d
def deficit (n : ℕ) : ℕ := 2*depth n+4
def heavySlack (n : ℕ) : ℕ := deficit n + output n 0 + 2
def bucketBound (n : ℕ) : ℝ := (2 : ℝ)^(deficit n + heavySlack n)

theorem labelWidth_eq (n d : ℕ) (normal : output n 0 < n) : labelWidth n d = 7*inputWidth n d := by
  have bound := Nat.le_max_left n d
  unfold labelWidth pivots inputWidth at *
  omega

variable {n d contexts : ℕ} (cut : Fin contexts → Fin n)

abbrev threshold (i : Fin contexts) : ℕ := (cut i).val+1

def tagWidth (i : Fin contexts) : ℕ := threshold cut i - min (threshold cut i) (deficit n)

abbrev source (normal : output n 0 < n) (i : Fin contexts) : NodeSpec :=
  sourceSpec d (threshold cut i) (Nat.succ_le_of_lt (cut i).isLt) normal false

theorem tagWidth_eq (normal : output n 0 < n) (i : Fin contexts) :
    tagWidth cut i = (source (d := d) cut normal i).hashWidth := by
  change threshold cut i - min (threshold cut i) (deficit n) = threshold cut i - deficit n
  omega

theorem seedWidth_eq (normal : output n 0 < n) (i : Fin contexts) :
    labelWidth n d - tagWidth cut i = (source (d := d) cut normal i).seedWidth := by
  rw [labelWidth_eq n d normal, tagWidth_eq cut normal i]
  rfl

/-- The context distribution is the actual public sampling law supplied by the
caller. The seed and tag are the exact source sizes used within each context. -/
def schedule (law : PMF (Fin contexts)) : TargetSchedule d (bucketBound n) where
  contexts := contexts
  contextLaw := law
  seedWidth i := labelWidth n d - tagWidth cut i
  t := threshold cut
  delta₁ i := min (threshold cut i) (deficit n)
  delta₃ _ := heavySlack n
  budget i := by
    unfold bucketBound
    exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.min_le_right ..) _)
  label _ seed y := matrixHash seed (V19SourceHiding.paddedValue n d y)

variable (law : PMF (Fin contexts)) (f : Bits n → Bits d) (normal : output n 0 < n)
  {seeds range : ℕ} (F : Fingerprints d range) (registers : Fin seeds ≃ Fin F.experiment.seeds)

/-- The IH circuit checks the original image through the source node's padded
Toeplitz label. The fingerprint is computed on the original image. -/
def format : Format (Fin contexts) d (labelWidth n d) seeds range where
  width := tagWidth cut
  width_le i := by
    have bound := (source (d := d) cut normal i).hashFit
    rw [labelWidth_eq n d normal, tagWidth_eq cut normal i]
    change (source (d := d) cut normal i).hashWidth ≤ 7*inputWidth n d
    change (source (d := d) cut normal i).hashWidth ≤ 2*inputWidth n d at bound
    omega
  seed_fit i _ := by
    have bound : tagWidth cut i ≤ 2*inputWidth n d :=
      (tagWidth_eq (d := d) cut normal i).le.trans (source (d := d) cut normal i).hashFit
    have hd := Nat.le_max_right n d
    change d ≤ inputWidth n d at hd
    change d + 2*tagWidth cut i - 1 ≤ labelWidth n d - tagWidth cut i
    rw [labelWidth_eq n d normal]
    omega
  heavy i := Finset.univ.filter ((schedule (d := d) cut law).heavy f i)
  fingerprint _ g y := F.experiment.hash (registers g) (F.value y)
  hash := (schedule (d := d) cut law).label

/-- The source tag hashes distinct original images with the exact collision
rate of the padded Toeplitz family, including an empty tag. -/
theorem sourceHash_collisions (i : Fin contexts) :
    SeededTreeHiding.UniformCollisions ((format cut law f normal F registers).hash i) := by
  have width : tagWidth cut i ≤ 2*inputWidth n d :=
    (tagWidth_eq (d := d) cut normal i).le.trans (source (d := d) cut normal i).hashFit
  have fits : 0 < tagWidth cut i →
      inputWidth n d+2*tagWidth cut i-1 ≤ labelWidth n d - tagWidth cut i := by
    rw [labelWidth_eq n d normal]
    omega
  intro x y different
  exact NativeToeplitz.uniformCollisions fits (V19SourceHiding.paddedValue n d x)
    (V19SourceHiding.paddedValue n d y) (fun eq => different ((V19SourceHiding.paddedValue n d).injective eq))

def target (v : (schedule (d := d) cut law).Context) : Bits (labelWidth n d) :=
  (format cut law f normal F registers).join v.1 v.2.1 v.2.2

@[simp] theorem targetSeed (v : (schedule (d := d) cut law).Context) :
    (format cut law f normal F registers).labelSeed v.1 (target cut law f normal F registers v) = v.2.1 :=
  (format cut law f normal F registers).labelSeed_join ..

@[simp] theorem targetTag (v : (schedule (d := d) cut law).Context) :
    (format cut law f normal F registers).labelTag v.1 (target cut law f normal F registers v) = v.2.2 :=
  (format cut law f normal F registers).labelTag_join ..

theorem compatible (v : (schedule (d := d) cut law).Context) (y : Bits d) :
    y ∈ (format cut law f normal F registers).compatible v.1 (target cut law f normal F registers v) ↔
      (schedule (d := d) cut law).heavy f v.1 y ∧ (schedule (d := d) cut law).label v.1 v.2.1 y = v.2.2 := by
  unfold Format.compatible
  have hseed := targetSeed cut law f normal F registers v
  have htag := targetTag cut law f normal F registers v
  rw [Finset.mem_filter, hseed, htag]
  change y ∈ Finset.univ.filter ((schedule (d := d) cut law).heavy f v.1) ∧ _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem join_wire {Θ : Type} {u q seeds r : ℕ} (F : Format Θ u q seeds r)
    (i : Θ) (s : F.Seed i) (a : F.Tag i) :
    List.ofFn (F.join i s a) = List.ofFn s ++ List.ofFn a := by
  have eq : q-F.width i+F.width i = q := Nat.sub_add_cancel (F.width_le i)
  have bits : F.join i s a = (Fin.append s a) ∘ Fin.cast eq.symm := by
    funext j
    by_cases pre : j.val < q-F.width i
    · let k : Fin (q-F.width i) := ⟨j.val,pre⟩
      have same : Fin.cast eq.symm j = Fin.castAdd _ k := Fin.ext rfl
      rw [Function.comp_apply, same, Fin.append_left]
      exact dite_eq_left pre
    · let k : Fin (F.width i) := ⟨j.val-(q-F.width i),by omega⟩
      have same : Fin.cast eq.symm j = Fin.natAdd _ k := Fin.ext (by simp [k]; omega)
      rw [Function.comp_apply, same, Fin.append_right]
      exact dite_eq_right pre
  rw [bits]
  exact (List.ofFn_congr eq _).symm.trans (List.ofFn_fin_append _ _)

theorem target_wire (v : (schedule (d := d) cut law).Context) :
    List.ofFn (target cut law f normal F registers v) = List.ofFn v.2.1 ++ List.ofFn v.2.2 :=
  join_wire ..

private theorem matrixHash_wire_cast {u a a' s s' : ℕ} (out : a = a') (seed : s = s')
    (g : Bits s) (x : Bits u) :
    List.ofFn (matrixHash g x : Bits a) =
      List.ofFn (matrixHash (g ∘ Fin.cast seed.symm) x : Bits a') := by
  subst a' s'
  rfl

/-- The abstract source-label checker sees exactly the label reconstructed
from the serialized padded image and seed by the real node verifier. -/
theorem label_wire (i : Fin contexts) (s : (format cut law f normal F registers).Seed i) (y : Bits d) :
    List.ofFn ((format cut law f normal F registers).label i s y) =
      List.ofFn ((source (d := d) cut normal i).label (V19SourceHiding.paddedValue n d y)
        (s ∘ Fin.cast (seedWidth_eq cut normal i).symm)) := by
  rw [Format.label, join_wire]
  have wire := (source (d := d) cut normal i).label_wire (V19SourceHiding.paddedValue n d y)
    (s ∘ Fin.cast (seedWidth_eq cut normal i).symm)
  rw [wire]
  congr 1
  · exact List.ofFn_congr (seedWidth_eq (d := d) cut normal i) s
  · exact matrixHash_wire_cast (tagWidth_eq (d := d) cut normal i)
      (seedWidth_eq (d := d) cut normal i) s (V19SourceHiding.paddedValue n d y)

theorem checkSource_wire (i : Fin contexts) {indices : ℕ}
    (index : Fin indices ≃ Bits (output n 0)) (τ : PublicTranscript (pivots n d) (output n 0))
    (z : Fin indices) (s : (format cut law f normal F registers).Seed i) (x : Bits n) :
    checkSource (format cut law f normal F registers) i index τ z s (f x) = true ↔
      verifyWireLabel (pivots n d) (output n 0) (encodeFrom 0 τ) (List.ofFn (index z))
        (List.ofFn ((source (d := d) cut normal i).label (V19SourceHiding.paddedImage f x)
          (s ∘ Fin.cast (seedWidth_eq cut normal i).symm))) = true := by
  rw [NativeIHSource.checkSource_wire, label_wire]
  rfl

/-- A valid return of the requested binary IH target gives the tag check
needed by the inverter, using the actual padded source-wire predicate. -/
theorem returned_tag (v : (schedule (d := d) cut law).Context) {indices : ℕ}
    (index : Fin indices ≃ Bits (output n 0)) (τ : PublicTranscript (pivots n d) (output n 0))
    (z : Fin indices) (s : (format cut law f normal F registers).Seed v.1) (x : Bits n)
    (requested : lookupIndex index τ z = target cut law f normal F registers v)
    (accepted : verifyWireLabel (pivots n d) (output n 0) (encodeFrom 0 τ) (List.ofFn (index z))
      (List.ofFn ((source (d := d) cut normal v.1).label (V19SourceHiding.paddedImage f x)
        (s ∘ Fin.cast (seedWidth_eq cut normal v.1).symm))) = true) :
    (schedule (d := d) cut law).label v.1 v.2.1 (f x) = v.2.2 := by
  let G := format cut law f normal F registers
  have hc := (checkSource_wire cut law f normal F registers v.1 index τ z s x).mpr accepted
  have lab : G.label v.1 s (f x) = target cut law f normal F registers v :=
    (of_decide_eq_true hc).symm.trans requested
  have seed : s = v.2.1 := (G.labelSeed_label v.1 s (f x)).symm.trans
    ((congrArg (G.labelSeed v.1) lab).trans (targetSeed cut law f normal F registers v))
  have tag : G.hash v.1 s (f x) = v.2.2 := (G.labelTag_label v.1 s (f x)).symm.trans
    ((congrArg (G.labelTag v.1) lab).trans (targetTag cut law f normal F registers v))
  exact (congrArg (fun seed => G.hash v.1 seed (f x)) seed).symm.trans tag

private def targetEquiv (i : Fin contexts) :
    ((schedule (d := d) cut law).Seed i × (schedule (d := d) cut law).Tag i) ≃ Bits (labelWidth n d) where
  toFun p := (format cut law f normal F registers).join i p.1 p.2
  invFun v := ((format cut law f normal F registers).labelSeed i v,
    (format cut law f normal F registers).labelTag i v)
  left_inv p := Prod.ext ((format cut law f normal F registers).labelSeed_join i p.1 p.2)
    ((format cut law f normal F registers).labelTag_join i p.1 p.2)
  right_inv v := by
    let G := format cut law f normal F registers
    change G.join i (G.labelSeed i v) (G.labelTag i v) = v
    funext j
    unfold Format.join
    split <;> rename_i h
    · rfl
    · unfold Format.labelTag
      congr 1
      apply Fin.ext
      simp
      omega

/-- Independently drawing the exact source seed and tag is uniform on the
binary IH target, including contexts whose hash tag is empty. -/
theorem target_law (i : Fin contexts) :
    ((PMF.uniformOfFintype ((schedule (d := d) cut law).Seed i)).bind fun s =>
      (PMF.uniformOfFintype ((schedule (d := d) cut law).Tag i)).map fun a =>
        target cut law f normal F registers ⟨i,s,a⟩) =
      PMF.uniformOfFintype (Bits (labelWidth n d)) := by
  let e := targetEquiv cut law f normal F registers i
  have h := PermutationDecoder.map_uniform e
  rw [NativeTape.Reader.uniform_pair, PMF.map_bind] at h
  simpa only [PMF.map_comp, Function.comp_def, e, targetEquiv, Equiv.coe_fn_mk, target] using h

abbrev Readout := ∀ v : (schedule (d := d) cut law).Context,
  TargetReadout f F ((schedule (d := d) cut law).heavy f v.1)
    (fun y => (schedule (d := d) cut law).label v.1 v.2.1 y = v.2.2)

def family (readout : Readout cut law f F) : Family f (bucketBound n) range :=
  ⟨schedule cut law, F, readout⟩

/-- The only dimension obligations left at the terminal branches are about
their own measured index and target registers. -/
structure TerminalWidths (readout : Readout cut law f F) : Prop where
  indices : ∀ v j, ((readout v).measured.terminal.branch j).indices = 2^output n 0
  labels : ∀ v j, ((readout v).measured.terminal.branch j).labels = 2^labelWidth n d

def commonLengths (readout : Readout cut law f F) (terminal : TerminalWidths cut law f F readout) :
    CommonLengths (family cut law f F readout) where
  k := ⟨output n 0,output_pos n 0⟩
  q := ⟨labelWidth n d,by unfold labelWidth; have := output_pos n 0; omega⟩
  width_le := Nat.le_add_right ..
  targetWidth i := Nat.sub_add_cancel ((format cut law f normal F registers).width_le i)
  indexCount := terminal.indices
  labelCount := terminal.labels

open RecorderArgument NativeSecurity

/-- Install the canonical source data around the actual source IH program
and terminal readout. The format equality fixes the executable local
verifier. The seed, tag, fingerprint and compatibility fields follow from
the one representation. The resulting inverter law uses the actual image
type, context sample, source seed, and measured terminal return law. -/
def ofProgram {K : Machines} {State : Type} {privateDimension : ℕ} {tau floor : ℝ}
    (fp : Fingerprints d K.fingerprints)
    (reindex : Fin (K.seedsPred+1) ≃ Fin fp.experiment.seeds)
    (readout : Readout cut law f fp) (terminal : TerminalWidths cut law f fp readout)
    (P : Program (Fin contexts) State d (pivots n d) (output n 0) K.T K.sites (K.paddedPred+1)
      privateDimension K.estimates (K.seedsPred+1) K.indices K.fingerprints)
    (coding : P.format = format cut law f normal fp reindex) (C : ℕ+)
    (chv : P.CHV law (family cut law f fp readout).terminal C)
    (positiveRange : 0 < K.fingerprints) (positiveTau : 0 < tau)
    (rangeBudget : (1 : ℝ) / K.fingerprints ≤
      (tau^2 / ((C : ℝ)*(2 : ℝ)^output n 0*(labelWidth n d : ℝ)^2) / bucketBound n)/2)
    (floorBudget : floor ≤
      (tau^2 / ((C : ℝ)*(2 : ℝ)^output n 0*(labelWidth n d : ℝ)^2) / bucketBound n)/2) :
    SourceData K f (family cut law f fp readout).transfer.inverterLaw tau floor where
  bucket := bucketBound n
  bucket_pos := by unfold bucketBound; positivity
  range_pos := positiveRange
  readout := family cut law f fp readout
  lengths := commonLengths cut law f normal fp reindex readout terminal
  rounds := pivots n d
  labelWidth := rfl
  State := State
  privateDimension := privateDimension
  ih := P
  constant := C
  chv := chv
  registers := reindex
  fingerprint θ g y := by rw [coding]; rfl
  target := target cut law f normal fp reindex
  targetSeed v := by rw [coding]; exact congrArg List.ofFn (targetSeed cut law f normal fp reindex v)
  targetTag v := by rw [coding]; exact congrArg List.ofFn (targetTag cut law f normal fp reindex v)
  compatible v y := by rw [coding]; exact compatible cut law f normal fp reindex v y
  implementation _ := rfl
  threshold_pos := positiveTau
  rangeBudget := by simpa [commonLengths, CommonLengths.M] using rangeBudget
  floorBudget := by simpa [commonLengths, CommonLengths.M] using floorBudget

end
end OwfCommit.V19SourceExtraction
