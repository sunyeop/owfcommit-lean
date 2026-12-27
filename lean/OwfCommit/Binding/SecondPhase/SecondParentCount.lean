import OwfCommit.Binding.SecondPhase.SecondJobGuard
import OwfCommit.Binding.SecondPhase.SecondTupleCount
import OwfCommit.Binding.TriangularTwo

/-! Once the first opening fixes the kept positions and the child jobs
finish, the actual second parent uses one fixed set of native labels. -/
namespace OwfCommit.SecondParentCount

open HonestOpening InteractiveHashing NativeHonestTree NativeTape.Reader NativeSenderOpening
open CausalIH GuardedJobIH PrivateStopping ParentLabels
open scoped Classical ENNReal

noncomputable section

section Labels

variable {m : ℕ} (width : Fin m → ℕ) (N : NodeSpec) (keep : Finset (Fin m))
  (childLists : Fin m → Finset Message)

/-- The full seed and native hash label of every admissible child tuple. -/
def labelSet : Finset (Bits (N.outputWidth + N.challenges)) :=
  NodeLabels.labels N (SecondTupleCount.fixedTuples width keep childLists) (serialize width)

/-- The native hash width remains after canceling the seed space. -/
def tupleDensity : ℝ :=
  ((SecondTupleCount.fixedTuples width keep childLists).card : ℝ) / (2 : ℝ)^N.hashWidth

theorem density_le : labelDensity (labelSet width N keep childLists) ≤ tupleDensity width N keep childLists := by
  have widths : N.outputWidth + N.challenges = N.seedWidth + N.hashWidth := by
    have out := N.outputFit
    have hash := N.hashFit
    unfold NodeSpec.challenges NodeSpec.seedWidth
    omega
  have card : ((labelSet width N keep childLists).card : ℝ) ≤
      ((SecondTupleCount.fixedTuples width keep childLists).card : ℝ) * (2 : ℝ)^N.seedWidth := by
    exact_mod_cast NodeLabels.card_labels N (SecondTupleCount.fixedTuples width keep childLists) (serialize width)
  have denominator : (2 : ℝ)^(N.outputWidth+N.challenges) = (2 : ℝ)^N.seedWidth * 2^N.hashWidth := by
    rw [← pow_add,widths]
  unfold labelDensity tupleDensity
  rw [denominator]
  calc
    _ ≤ ((SecondTupleCount.fixedTuples width keep childLists).card : ℝ) * (2 : ℝ)^N.seedWidth /
        ((2 : ℝ)^N.seedWidth * 2^N.hashWidth) := div_le_div_of_nonneg_right card (by positivity)
    _ = _ := by field_simp

def outputs (τ : PublicTranscript N.challenges N.outputWidth) : Finset (Bits N.outputWidth) :=
  Finset.univ.filter fun z => lookup τ z ∈ labelSet width N keep childLists

/-- Every checked, serialized seed and tuple is counted, regardless of
which witness the sender would choose to reveal. -/
theorem mem_outputs_iff (H : Primitives) (node : NodePrimitives H)
    (τ : PublicTranscript N.challenges N.outputWidth) (z : Bits N.outputWidth) :
    z ∈ outputs width N keep childLists τ ↔
      ∃ tuple ∈ SecondTupleCount.fixedTuples width keep childLists,
        (serialize width tuple).length = N.inputWidth ∧ ∃ seed : Bits N.seedWidth,
          verifyWireLabel N.challenges N.outputWidth (encodeFrom 0 τ) (List.ofFn z)
            (List.ofFn seed ++ H.nodeHash N.hashWidth (List.ofFn seed) (serialize width tuple)) = true := by
  simp only [outputs,Finset.mem_filter,Finset.mem_univ,true_and]
  exact NodeLabels.lookup_mem_iff N (SecondTupleCount.fixedTuples width keep childLists) (serialize width) H node τ z

/-- Decode the sender-first triangular job slice, with empty output on
an incomplete or malformed slice. -/
def words (localWire : Transcript) : Finset Message :=
  match (TreeCandidates.compress localWire).bind (decodeFrom N.challenges N.outputWidth 0) with
  | none => ∅
  | some τ => (outputs width N keep childLists τ).image List.ofFn

@[simp] theorem words_exchanges (τ : PublicTranscript N.challenges N.outputWidth) :
    words width N keep childLists (exchanges 0 τ) = (outputs width N keep childLists τ).image List.ofFn := by
  rw [← expand_ih,words,TreeCandidates.compress_expand,Option.bind_some,decodeFrom_encodeFrom]

end Labels

section Job

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n)) {C : Circuit} (D : Recording C)
  (prior later : Jobs) (id : ℕ) (N : NodeSpec)
  {m : ℕ} (width : Fin m → ℕ) (keep : Finset (Fin m)) (childLists : Fin m → Finset Message)

private abbrev R := ExchangeGrammar.rule K f
private abbrev j := SecondJobGuard.start K f n i prior

/-- Candidate set read from the actual completed job's local public wire.
The original guarded job, with its exact conditional state, is the sampler. -/
def jobWords (p : Row D) : PMF (Finset Message) :=
  (ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 (j K f n i prior) (some p)).map fun
    | none => ∅
    | some q => words width N keep childLists ((q.transcript.drop (j K f n i prior)).take N.rounds)

/-- The raw guarded job slice and the fresh triangular sender produce
the same candidate law, with every aborted run retained. -/
theorem jobWords_eq
    (partition : secondOrder (SourceCompletion.shape K f n normal i) = prior ++ (id,N) :: later)
    (p : Row D) (chosen : (p.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true])
    (atClock : p.transcript.length = j K f n i prior) :
    jobWords K f n i D prior N width keep childLists p =
      ((wireSender C ((R K f).valid n) (j K f n i prior)).run N.challenges N.outputWidth 0 (wireState D p)).map
        (fun o => o.elim ∅ fun x => (outputs width N keep childLists x.1).image List.ofFn) := by
  let cut := j K f n i prior
  let law := ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 cut (some p)
  let decode : Option (PublicTranscript N.challenges N.outputWidth × Row D) → Finset Message :=
    fun o => o.elim ∅ fun x => (outputs width N keep childLists x.1).image List.ofFn
  have observe : jobWords K f n i D prior N width keep childLists p =
      (law.map (readJob D N.challenges N.outputWidth 0 cut)).map decode := by
    rw [jobWords,PMF.map_comp]
    apply congrArg (fun read => law.map read)
    funext o
    rcases o with _ | q
    · rfl
    · simp only [Function.comp_apply,readJob,words,decode,NodeSpec.rounds]
      cases (TreeCandidates.compress ((q.transcript.drop cut).take (2*N.challenges))).bind
        (decodeFrom N.challenges N.outputWidth 0) <;> rfl
  rw [observe]
  have replay := SecondJobGuard.job_wire K f n normal i prior later id N partition D p chosen atClock
  dsimp only at replay
  rw [replay,PMF.map_comp]
  have run := wireSender_run C ((R K f).valid n) cut N.challenges N.outputWidth 0 (wireState D p)
  rw [Nat.mul_zero,Nat.add_zero] at run
  rw [← run]
  apply congrArg (fun read => ((wireSender C ((R K f).valid n) cut).run N.challenges N.outputWidth 0
    (wireState D p)).map read)
  funext o
  cases o <;> rfl

private theorem native_bounds (C : Circuit) (live : Transcript → Bool) (j : ℕ) (state : WireState C)
    (Γ : Finset (Bits (N.outputWidth+N.challenges))) :
    let μ := (wireSender C live j).run N.challenges N.outputWidth 0 state
    expect μ (score (meanReward Γ)) ≤ hnorvMean Γ ∧
      (μ.map (fun o => o.elim false fun x => decide (2 ≤ compatibleCount Γ x.1))) true ≤ hnorvTwo 52 Γ := by
  dsimp only
  let S := wireSender C live j
  have classical := TriangularTwo.fixedSet N.challenges N.outputWidth
  refine ⟨(run_le_deterministic S N.challenges N.outputWidth 0 state _).trans (classical.mean Γ _), ?_⟩
  rw [← expect_indicator]
  have same : (fun o : Option (PublicTranscript N.challenges N.outputWidth × WireState C) =>
      if o.elim false (fun x => decide (2 ≤ compatibleCount Γ x.1)) then (1 : ℝ≥0∞) else 0) = score (twoReward Γ) := by
    funext o
    cases o <;> simp [score,twoReward]
  rw [same]
  exact (run_le_deterministic S N.challenges N.outputWidth 0 state _).trans (classical.two_capped Γ _)

/-- Both triangular IH bounds apply conditionally to every entry posterior
of an actual second parent. Aborts have no candidates and cannot score two. -/
theorem job_bounds
    (partition : secondOrder (SourceCompletion.shape K f n normal i) = prior ++ (id,N) :: later)
    (p : Row D) (chosen : (p.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true])
    (atClock : p.transcript.length = j K f n i prior) :
    let μ := jobWords K f n i D prior N width keep childLists p
    let ρ := tupleDensity width N keep childLists
    expect μ (fun S => (S.card : ℝ≥0∞)) ≤ ENNReal.ofReal (24 + (2 : ℝ)^(N.outputWidth+1)*ρ) ∧
      (μ.map (fun S => decide (2 ≤ S.card))) true ≤ min 1 (ENNReal.ofReal
        (52 * ((N.outputWidth+N.challenges : ℕ) : ℝ)^4 * Real.sqrt ((2 : ℝ)^N.outputWidth*ρ))) := by
  dsimp only
  let Γ := labelSet width N keep childLists
  have bounds := native_bounds N C ((R K f).valid n) (j K f n i prior) (wireState D p) Γ
  rw [jobWords_eq K f n normal i D prior later id N width keep childLists partition p chosen atClock]
  have density := density_le width N keep childLists
  constructor
  · rw [expect_map]
    have same : (fun o : Option (PublicTranscript N.challenges N.outputWidth × WireState C) =>
        ((o.elim ∅ fun x => (outputs width N keep childLists x.1).image List.ofFn).card : ℝ≥0∞)) =
        score (meanReward Γ) := by
      funext o
      rcases o with _ | ⟨τ,s⟩
      · simp [score]
      · simp only [Option.elim_some,Finset.card_image_of_injective _ List.ofFn_injective]
        rfl
    rw [same]
    exact bounds.1.trans (ENNReal.ofReal_le_ofReal (add_le_add_right
      (mul_le_mul_of_nonneg_left density (by positivity)) _))
  · rw [PMF.map_comp]
    have same : ((fun S : Finset Message => decide (2 ≤ S.card)) ∘
        (fun o : Option (PublicTranscript N.challenges N.outputWidth × WireState C) =>
          o.elim ∅ fun x => (outputs width N keep childLists x.1).image List.ofFn)) =
        (fun o => o.elim false fun x => decide (2 ≤ compatibleCount Γ x.1)) := by
      funext o
      rcases o with _ | ⟨τ,s⟩
      · rfl
      · simp only [Function.comp_apply,Option.elim_some,Finset.card_image_of_injective _ List.ofFn_injective]
        rfl
    rw [same]
    refine bounds.2.trans (min_le_min le_rfl (ENNReal.ofReal_le_ofReal ?_))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left density (by positivity))

end Job
end
end OwfCommit.SecondParentCount
