import V19MarkedDraw

/-! Forced second-branch readout on the first-hit execution, retaining
the probabilities of runs lost before the selected copy. -/
namespace OwfCommit.V19MarkedSecond

open NativeSenderOpening V19PrivateStopping V19PublicKey V19RecordedRun V19InstrumentReflection
open V19SecondReadout V19UnlistedOpening V19SenderUnlisted
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
variable (D : Recording C) (choose : Predicate D (A I f) n) (active : Active (A I f) n)
  {W : ℕ} (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
  (i : Fin ((A I f).copies.count n))
private abbrev fair := V19MarkedDraw.fair D (A I f) n R choose active slots i
private abbrev forced := V19MarkedDraw.forced D (A I f) n R choose active slots i
private abbrev e := V19MarkedDraw.index D (A I f) n R choose active slots i
variable (L : Implementation C) (negate : Bool) (positive : 1 ≤ n)
private abbrev m := V19RecordedSecond.measurement I f C R n i L negate positive (W := W)

private theorem zero_first (x : Bits (F.width n))
    (u : V19RecordedSecond.Draw I f C R n W) (hs : u ∈ (forced I f C R n D choose active slots i false).support) :
    (m I f C R n i L negate positive u).words (some x) = 0 := by
  rcases u with ⟨s,tape,_ | p⟩
  · change PMF.pure (none : Option (Bits (F.width n))) (some x) = 0
    simp
  · by_contra yes
    obtain ⟨row,parsed,_,_,_⟩ := measured_fresh C L I.wire f R n i negate positive
      (fun _ => V19RecordedSecond.savedWords n s) ((PMF.mem_support_iff _ _).mpr yes)
    obtain ⟨live,b⟩ := V19MarkedDraw.forced_supported D (A I f) n R choose active slots i false hs
    obtain ⟨tapeEq,answered⟩ := V19MarkedDraw.fair_answered D (A I f) n R choose active slots i live
    have header := row.header
    rw [← parse_transcript C I.wire f R n i parsed] at header
    rw [← tapeEq] at answered
    have he := V19BranchExecution.header_branch_of_replies (A I f) n i R C row.normal answered header
    rw [tapeEq,b] at he
    exact Bool.false_ne_true (he.symm.trans row.second)

/-- A fixed fresh word gets exactly its fair half of a forced run. The
private record, posteriors, and all previous branch choices are retained. -/
theorem word_atom (x : Bits (F.width n)) :
    V19RecordedSecond.words I f C R n i L negate positive (fair I f C R n D choose active slots i) (some x) =
      (1/2 : ℝ≥0∞) * V19RecordedSecond.words I f C R n i L negate positive
        (forced I f C R n D choose active slots i true) (some x) := by
  let μ := forced I f C R n D choose active slots i
  let read := fun (u : V19RecordedSecond.Draw I f C R n W) => (m I f C R n i L negate positive u).words
  have zero : ((μ false).bind read) (some x) = 0 := by
    rw [PMF.bind_apply]
    exact ENNReal.tsum_eq_zero.mpr fun u => by
      by_cases h : u ∈ (μ false).support
      · exact mul_eq_zero.mpr (Or.inr (zero_first I f C R n D choose active slots i L negate positive x u h))
      · exact mul_eq_zero.mpr (Or.inl (not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr h)))
  change ((V19MarkedDraw.fair D (A I f) n R choose active slots i).bind read) (some x) = _
  rw [V19MarkedDraw.fair_mixture,PMF.bind_bind,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  change _ * ((μ true).bind read) (some x) + _ * ((μ false).bind read) (some x) = _
  rw [zero]
  simp [PMF.uniformOfFintype_apply,one_div]
  rfl

def fresh := V19RecordedSecond.words I f C R n i L negate positive (forced I f C R n D choose active slots i true)

theorem fresh_word (x : Bits (F.width n))
    (seen : some x ∈ (fresh I f C R n D choose active slots i L negate positive).support) :
    ∃ (s : Slots F n W) (tape : V19KeyInjection.Tape (A I f) n) (p : Position C (P I f R) n)
      (row : Row (A I f) R n i (localTest C (P I f R) n p)),
      (s,tape,some p) ∈ (forced I f C R n D choose active slots i true).support ∧
      x ∉ V19RecordedSecond.savedWords n s ∧ publicWord row positive = some x ∧
      F.targetHashGame.hash n (key row) x = row.head.hash ∧
      row.head.key = ((A I f).setup n).key ((A I f).copies.receiverTape n tape i) := by
  obtain ⟨⟨s,tape,_ | p⟩,hf,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  · change some x ∈ (PMF.pure (none : Option (Bits (F.width n)))).support at seen
    simp at seen
  · obtain ⟨row,parsed,read,absent,hash⟩ := measured_fresh C L I.wire f R n i negate positive
      (fun _ => V19RecordedSecond.savedWords n s) seen
    obtain ⟨hq,_⟩ := V19MarkedDraw.forced_supported D (A I f) n R choose active slots i true hf
    obtain ⟨same,answered⟩ := V19MarkedDraw.fair_answered D (A I f) n R choose active slots i hq
    rw [← same] at answered
    have header := row.header
    rw [← parse_transcript C I.wire f R n i parsed] at header
    have k := V19SenderKey.header_key_of_replies C _ n i R row.normal answered header
    exact ⟨s,tape,p,row,hf,absent,read,hash,same ▸ k⟩

def average (score : Measurement (F.width n) → ℝ) : ℝ :=
  let μ := fair I f C R n D choose active slots i
  let ix := e I f C R n D choose active slots i
  ∑ j, ProverResponseLaw.prefixWeight μ ix j * score (m I f C R n i L negate positive (ix j).val)

theorem gap_bound :
    4*(average I f C R n D choose active slots i L negate positive Measurement.gap)^2 ≤
      average I f C R n D choose active slots i L negate positive Measurement.verified *
        ((((fresh I f C R n D choose active slots i L negate positive).map Option.isSome) true).toReal / 2) := by
  let μ := fair I f C R n D choose active slots i
  let ix := e I f C R n D choose active slots i
  have h := Measurement.weighted μ ix (m I f C R n i L negate positive) (fun u _ =>
    row_bounds C L I.wire f R n i negate positive (fun _ => V19RecordedSecond.savedWords n u.1) u.2.2)
  have success (p : PMF (Option (Bits (F.width n)))) : (p.map Option.isSome) true = ∑ x, p (some x) := by
    rw [PMF.map_apply,tsum_fintype,Fintype.sum_option]
    simp
  change 4*(average I f C R n D choose active slots i L negate positive Measurement.gap)^2 ≤
    average I f C R n D choose active slots i L negate positive Measurement.verified *
      (((V19RecordedSecond.words I f C R n i L negate positive μ).map Option.isSome) true).toReal at h
  rw [success] at h ⊢
  rw [show (∑ x, V19RecordedSecond.words I f C R n i L negate positive μ (some x)) =
      (1/2 : ℝ≥0∞) * ∑ x, fresh I f C R n D choose active slots i L negate positive (some x) by
        simp only [μ,word_atom I f C R n D choose active slots i L negate positive,fresh,Finset.mul_sum],
      ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h
  simpa only [div_eq_mul_inv,one_mul,mul_comm (2 : ℝ)⁻¹] using h
end
end OwfCommit.V19MarkedSecond
