import OwfCommit.Extraction.CHV.IdealStrategy
import OwfCommit.Extraction.CHV.GameComposition

/-!
# Local comparisons through the scheduled CHV experiment

The two programs may use different quantum spaces and different fine
outcome labels. Their shared outcomes are the reported row and the reached
control. The comparison retains the unconditional branch matrices and
allows a report-dependent relation between the quantum spaces. Terminal
linear tests can ignore abort; they never use normalized posteriors.
-/

namespace OwfCommit.CHVScheduleComparison

open ClassicalInteraction HeavyParentInstrument CHVIdealStrategy Matrix
open scoped Classical ENNReal
noncomputable section

abbrev Test (X : Type) (d r : ℕ) := X → JointOperator d r →ₗ[ℂ] ℂ
abbrev Relation (g d r : ℕ) := JointOperator g r → JointOperator d r → Prop

section Branches

variable {X Y : Type} {d g r : ℕ}

/-- Sum the hidden Kraus paths that make the same public report. The
report type itself may be infinite. -/
def reported (P : Program X d) (x : X) (ρ : JointOperator d r) : JointOperator d r :=
  ∑ p : P.Path, if P.report p = x then P.instrument.branch p ρ else 0

def reports (P : Program X d) : Finset X :=
  Finset.univ.image P.report

theorem mem_reports (P : Program X d) (p : P.Path) : P.report p ∈ reports P :=
  Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

def score (P : Program X d) (f : Test X d r) (ρ : JointOperator d r) : ℂ :=
  ∑ p : P.Path, f (P.report p) (P.instrument.branch p ρ)

private theorem score_zero (P : Program X d) (f : Test X d r) : score P f 0 = 0 := by
  simp [score, Instrument.branch]

private theorem score_sum {ι : Type} (P : Program X d) (f : Test X d r)
    (s : Finset ι) (ρ : ι → JointOperator d r) :
    score P f (∑ i ∈ s, ρ i) = ∑ i ∈ s, score P f (ρ i) := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have h := @InstrumentComposition.branch_sum P.Path P.pathFintype d P.instrument p r ι s ρ
  exact (congrArg (f (P.report p)) h).trans (map_sum _ _ _)

private theorem score_smul (P : Program X d) (f : Test X d r)
    (a : ℝ) (ρ : JointOperator d r) : score P f (a • ρ) = a • score P f ρ := by
  simp only [score, InstrumentComposition.branch_smul, LinearMap.map_smul_of_tower,
    Finset.smul_sum]

theorem score_continueWith (P : Program X d) (next : X → Program Y d)
    (f : Test Y d r) (ρ : JointOperator d r) (s : Finset X)
    (contains : ∀ p : P.Path, P.report p ∈ s) :
    score (P.continueWith next) f ρ =
      ∑ x ∈ s, score (next x) f (reported P x ρ) := by
  have fine : score (P.continueWith next) f ρ =
      ∑ p : P.Path, score (next (P.report p)) f (P.instrument.branch p ρ) := by
    change (∑ p : Σ p : P.Path, (next (P.report p)).Path,
      f ((P.continueWith next).report p) ((P.continueWith next).instrument.branch p ρ)) = _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro z _
    change f ((next (P.report p)).report z)
      ((keepDependent P.instrument (fun a => (next (P.report a)).instrument)).branch ⟨p,z⟩ ρ) = _
    rw [keepDependent_branch]
  rw [fine]
  symm
  calc
    _ = ∑ x ∈ s, ∑ p : P.Path, if P.report p = x then
          score (next (P.report p)) f (P.instrument.branch p ρ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [reported, score_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases he : P.report p = x
      · simp [he]
      · simp [he, score_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp [eq_comm, contains p]

theorem score_pair (P : Program X g) (L : Program X d)
    (global : X → Program Y g) (native : X → Program Y d)
    (f : Test Y g r) (e : Test Y d r)
    (ρ : JointOperator g r) (σ : JointOperator d r)
    (compare : ∀ x, score (global x) f (reported P x ρ) =
      score (native x) e (reported L x σ)) :
    score (P.continueWith global) f ρ = score (L.continueWith native) e σ := by
  let s := reports P ∪ reports L
  rw [score_continueWith _ _ _ _ s (fun p => Finset.mem_union_left _ (mem_reports P p)),
    score_continueWith _ _ _ _ s (fun p => Finset.mem_union_right _ (mem_reports L p))]
  exact Finset.sum_congr rfl fun x _ => compare x

@[simp] theorem score_pure (x : X) (f : Test X d r) (ρ : JointOperator d r) :
    score (Program.pure x d) f ρ = f x ρ := by
  unfold score
  change (∑ _ : Unit, f x ((InstrumentComposition.sample (PMF.pure ()) d).branch () ρ)) = _
  simp [InstrumentComposition.sample_branch]

theorem score_draw_continueWith [Fintype X] (μ : PMF X) (next : X → Program Y d)
    (f : Test Y d r) (ρ : JointOperator d r) :
    score ((Program.draw μ d).continueWith next) f ρ =
      ∑ x : X, (μ x).toReal • score (next x) f ρ := by
  rw [score_continueWith _ _ _ _ Finset.univ (fun _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro x _
  have he : reported (Program.draw μ d) x ρ = (μ x).toReal • ρ := by
    unfold reported
    change (∑ p : X, if p = x then (InstrumentComposition.sample μ d).branch p ρ else 0) = _
    simp [InstrumentComposition.sample_branch]
  rw [he, score_smul]

open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput

theorem score_reportMap (P : Program X d) (label : X → Y) (f : Test Y d r)
    (ρ : JointOperator d r) :
    score (OwfCommit.CHVSourceInput.reportMap P label) f ρ = score P (f ∘ label) ρ :=
  rfl

/-- The linear terminal test of a report-dependent measurement. -/
def measurementTest (J : X → Instrument Bool d) (b : Bool) : Test X d r := fun x =>
  { toFun := fun ρ => ((J x).branch b ρ).trace
    map_add' := fun ρ σ => by
      simp only [Instrument.branch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
        Matrix.trace_add]
    map_smul' := fun c ρ => by
      simp only [Instrument.branch, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
        Matrix.trace_smul, RingHom.id_apply] }

theorem score_measurement (P : Program X d) (J : X → Instrument Bool d) (b : Bool)
    (ρ : JointOperator d r) :
    score P (measurementTest J b) ρ =
      ((InstrumentComposition.thenBranch P.instrument
        (fun x => J (P.report x))).branch b ρ).trace := by
  rw [InstrumentComposition.thenBranch_branch, Matrix.trace_sum]
  rfl

open CHVGameComposition

private theorem score_readout [Fintype X] (P : Program X d) (J : X → Instrument Bool d)
    (b : Bool) (ρ : JointOperator d r) :
    score P (measurementTest J b) ρ =
      ((Tree.step (RecorderMarginals.readout P.instrument P.report)
        (fun x => Tree.output (J x))).instrument.branch b ρ).trace := by
  rw [Tree.instrument, InstrumentComposition.thenBranch_branch, Matrix.trace_sum]
  simp_rw [RecorderMarginals.readout_branch]
  change score P (measurementTest J b) ρ =
    ∑ x : X, measurementTest J b x (reported P x ρ)
  simp only [score, reported, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (P.report p)]
  · simp
  · intro x _ hn
    simp [hn.symm]
  · simp

/-- If the common report space is finite and the comparison comes from
actual marginal maps, the score also agrees by the adaptive tree theorem. -/
theorem score_of_marginals [Fintype X] (P : Program X g) (L : Program X d)
    (J : X → Instrument Bool g) (K : X → Instrument Bool d)
    (cut : Marginal g d r) (after : X → Marginal g d r)
    (row : ∀ x ρ, after x (reported P x ρ) = reported L x (cut ρ))
    (read : ∀ x b ρ, ((J x).branch b ρ).trace = ((K x).branch b (after x ρ)).trace)
    (b : Bool) (ρ : JointOperator g r) :
    score P (measurementTest J b) ρ = score L (measurementTest K b) (cut ρ) := by
  rw [score_readout, score_readout]
  have eq : Matches r
      (.step (RecorderMarginals.readout P.instrument P.report) (fun x => .output (J x)))
      (.step (RecorderMarginals.readout L.instrument L.report) (fun x => .output (K x))) cut := by
    apply Matches.step after
    · intro x ρ
      simpa only [RecorderMarginals.readout_branch, reported] using row x ρ
    · intro x
      exact Matches.output (read x)
  exact eq.terminal b ρ

end Branches

section Schedule

open InteractiveHashing
open private OwfCommit.CHVIdealStrategy.prepend from OwfCommit.Extraction.CHV.IdealStrategy

variable {H Q : Type} {g d ref : ℕ}
    {G : ∀ pos w q, Node Q g pos w q} {L : ∀ pos w q, Node Q d pos w q}

/-- Compare successful raw row reports, with an invariant on the reached
branch state. The extra history argument permits different marginals on
different completed rows even when they reach the same control. -/
structure LocalComparison (H : Type) (ref : ℕ)
    (G : ∀ pos w q, Node Q g pos w q) (L : ∀ pos w q, Node Q d pos w q) where
  related : H → (pos width : ℕ) → Bits width → Q → Relation g d ref
  advance : H → (pos w : ℕ) → Bits w → Bool → Q → Option (Bits (w+1)) → H
  rewind : ∀ past pos w (y : Bits (w+1)) q ρ σ, related past pos (w+1) y q ρ σ →
    ∀ (row : Bits w) (b : Bool) (next : Q),
      related (advance past pos w row b next none) (pos+1) w (Fin.tail y) next
        (reported ((G pos w q).rewind y) (some (row,b,next)) ρ)
        (reported ((L pos w q).rewind y) (some (row,b,next)) σ)
  recordThenRewind : ∀ past pos w (y : Bits (w+1)) q ρ σ,
    related past pos (w+1) y q ρ σ →
    ∀ (row : Bits w) (b : Bool) (next : Q) (z : Bits (w+1)),
      related (advance past pos w row b next (some z)) (pos+1) w (Fin.tail z) next
        (reported (G pos w q).recordThenRewind (some (row,b,next,z)) ρ)
        (reported (L pos w q).recordThenRewind (some (row,b,next,z)) σ)

variable (C : LocalComparison H ref G L)

/-- On a successful report, the final measurement agrees on related
outputs. Failed or malformed reports contribute zero to acceptance. -/
structure Compatible (r k pos : ℕ)
    (f : Test (Option (PublicTranscript r k × Q)) g ref)
    (e : Test (Option (PublicTranscript r k × Q)) d ref) : Prop where
  abortGlobal : f none = 0
  abortNative : e none = 0
  terminal : ∀ past (t : PublicTranscript r k) tail q ρ σ,
    C.related past (pos+r) k tail q ρ σ → f (some (t,q)) ρ = e (some (t,q)) σ

theorem Compatible.prepend {r k pos : ℕ}
    {f : Test (Option (PublicTranscript (r+1) k × Q)) g ref}
    {e : Test (Option (PublicTranscript (r+1) k × Q)) d ref}
    (h : Compatible C (r+1) k pos f e) (row : Bits (k+r)) (b : Bool) :
    Compatible C r k (pos+1)
      (f ∘ Option.map (fun (t,q) => (((row,b),t),q)))
      (e ∘ Option.map (fun (t,q) => (((row,b),t),q))) where
  abortGlobal := h.abortGlobal
  abortNative := h.abortNative
  terminal past t tail q ρ σ hρ :=
    h.terminal past ((row,b),t) tail q ρ σ
      (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hρ)

theorem normal_score (r k pos : ℕ) (past : H) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) g ref)
    (e : Test (Option (PublicTranscript r k × Q)) d ref)
    (hf : Compatible C r k pos f e) (ρ : JointOperator g ref) (σ : JointOperator d ref)
    (hρ : C.related past pos (k+r) y q ρ σ) :
    score (normal G r k pos y q) f ρ = score (normal L r k pos y q) e σ := by
  induction r generalizing past pos q ρ σ with
  | zero =>
    exact (score_pure (some ((),q)) f ρ).trans
      ((hf.terminal past () y q ρ σ hρ).trans (score_pure (some ((),q)) e σ).symm)
  | succ r ih =>
    simp only [normal]
    apply score_pair
    rintro (_ | ⟨row,b,next⟩)
    · simp only [score_pure, hf.abortGlobal, hf.abortNative, LinearMap.zero_apply]
    · have hz := C.rewind past pos (k+r) y q ρ σ hρ row b next
      simp only [OwfCommit.CHVIdealStrategy.prepend, score_reportMap]
      exact ih _ _ _ _ _ _ (hf.prepend C row b) _ _ hz

theorem switchAt_score (r k pos : ℕ) (i : Fin r) (past : H) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) g ref)
    (e : Test (Option (PublicTranscript r k × Q)) d ref)
    (hf : Compatible C r k pos f e) (ρ : JointOperator g ref) (σ : JointOperator d ref)
    (hρ : C.related past pos (k+r) y q ρ σ) :
    score (switchAt G r k pos i y q) f ρ = score (switchAt L r k pos i y q) e σ := by
  induction r generalizing past pos q ρ σ with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [switchAt, Fin.cases_zero]
      apply score_pair
      rintro (_ | ⟨row,b,next,z⟩)
      · simp only [score_pure, hf.abortGlobal, hf.abortNative, LinearMap.zero_apply]
      · have hz := C.recordThenRewind past pos (k+r) y q ρ σ hρ row b next z
        simp only [OwfCommit.CHVIdealStrategy.prepend, score_reportMap]
        exact normal_score C r k _ _ _ _ _ _ (hf.prepend C row b) _ _ hz
    · simp only [switchAt, Fin.cases_succ]
      apply score_pair
      rintro (_ | ⟨row,b,next⟩)
      · simp only [score_pure, hf.abortGlobal, hf.abortNative, LinearMap.zero_apply]
      · have hz := C.rewind past pos (k+r) y q ρ σ hρ row b next
        simp only [OwfCommit.CHVIdealStrategy.prepend, score_reportMap]
        exact ih _ j _ _ _ _ _ (hf.prepend C row b) _ _ hz

/-- The independently sampled strategy index gives the same linear
terminal score once the local row comparison has been installed. -/
theorem choose_score (r k pos : ℕ) (past : H) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) g ref)
    (e : Test (Option (PublicTranscript r k × Q)) d ref)
    (hf : Compatible C r k pos f e) (ρ : JointOperator g ref) (σ : JointOperator d ref)
    (hρ : C.related past pos (k+r) y q ρ σ) :
    score (choose G r k pos y q) f ρ = score (choose L r k pos y q) e σ := by
  simp only [choose, score_draw_continueWith]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [branch_zero] using normal_score C r k pos past y q f e hf ρ σ hρ
  · simpa only [branch_succ] using switchAt_score C r k pos j past y q f e hf ρ σ hρ

/-- Born-score form for the actual scheduled sender, with arbitrary
report-controlled terminal instruments and an untouched reference. -/
theorem choose_measurement (r k pos : ℕ) (past : H) (y : Bits (k+r)) (q : Q)
    (J : Option (PublicTranscript r k × Q) → Instrument Bool g)
    (K : Option (PublicTranscript r k × Q) → Instrument Bool d)
    (hf : Compatible C r k pos (measurementTest J true) (measurementTest K true))
    (ρ : JointOperator g ref) (σ : JointOperator d ref)
    (hρ : C.related past pos (k+r) y q ρ σ) :
    ((InstrumentComposition.thenBranch (choose G r k pos y q).instrument
      (fun z => J ((choose G r k pos y q).report z))).branch true ρ).trace =
    ((InstrumentComposition.thenBranch (choose L r k pos y q).instrument
      (fun z => K ((choose L r k pos y q).report z))).branch true σ).trace := by
  rw [← score_measurement, ← score_measurement]
  exact choose_score C r k pos past y q _ _ hf ρ σ hρ

end Schedule
end
end OwfCommit.CHVScheduleComparison
