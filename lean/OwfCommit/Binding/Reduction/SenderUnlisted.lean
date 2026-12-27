import OwfCommit.Opening.UnlistedOpening
import OwfCommit.Protocol.BranchExecution

/-! Weigh the second-branch share gap by actual sender runs, with a saved
list read before the selected key. The forced experiment returns the checked
string from the public first opening on a successful reflection. -/
namespace OwfCommit.SenderUnlisted

open NativeSenderOpening SecondReadout UnlistedOpening InstrumentReflection
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {K : ProtocolGrid.KeyWire F}
  {f : FunctionFamily d} {R : PublicStop.Rule} {n : ℕ}
private abbrev A := ProtocolGrid.schedule K f
private abbrev P := R.protocol (A (K := K) (f := f)).copies.protocol
variable {i : Fin ((ProtocolGrid.schedule K f).copies.count n)} {test : OpeningTest}
  (D : Row (ProtocolGrid.schedule K f) R n i test) (G : PhysicalReadout.Dilation test.dim)

/-- On success the output coordinate has a checked local witness, so the
string can be read from the already public wire. -/
def wordLaw (positive : 1 ≤ n) : PMF (Option (Bits (F.width n))) :=
  (D.response G).map (fun out => out.bind (fun _ => publicWord D positive))

theorem wordLaw_success (positive : 1 ≤ n) :
    (((wordLaw D G positive).map Option.isSome) true).toReal = D.transitionMass G := by
  rw [wordLaw,PMF.map_comp]
  refine Eq.trans ?_ (D.response_success G)
  congr 1
  simp only [PMF.map_apply,tsum_fintype,Fintype.sum_option,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  by_cases live : some (b,j) ∈ (D.response G).support
  · obtain ⟨_,_,O,_,_,_⟩ := D.positive_coordinate G (D.response_support G live)
    simp [checked_word D positive O]
  · have zero := not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr live)
    simp [zero]

/-- At every successful atom the reported public word equals the measured
opening string and is fresh for this very list. -/
theorem wordLaw_fresh (positive : 1 ≤ n) {saved : List (Bits (F.width n))}
    (unlisted : unlistedDigest D saved) {x : Bits (F.width n)}
    (observed : some x ∈ (wordLaw D G positive).support) :
    publicWord D positive = some x ∧ x ∉ saved ∧ F.targetHashGame.hash n (key D) x = D.head.hash ∧
      ∃ (b : Bool) (j : Fin (Row.space G)) (w v : Message) (O : D.Checked (!b) w) (I : D.Checked b v),
        (ProtocolGrid.schedule K f).copies.copyWitness n (test.witness (Row.system G j)) i = some w ∧
        x = NativeTrialCoupling.castWord (ProtocolGrid.inputWidth K f n positive) O.σ ∧ O.σ = I.σ := by
  obtain ⟨o,supported,wire⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  rcases o with _ | ⟨b,j⟩
  · cases wire
  · obtain ⟨y,m,s,O,I,read,absent,hash,measured,cast,same⟩ :=
      positive_fresh D positive unlisted G (D.response_support G supported)
    have xy : y = x := by simpa only [Option.bind_some,read,Option.some.injEq] using wire
    subst x
    exact ⟨read,absent,hash,b,j,m,s,O,I,measured,cast,same⟩

structure Measurement (width : ℕ) where
  gap : ℝ
  verified : ℝ
  words : PMF (Option (Bits width))

def skipped (width : ℕ) : Measurement width := ⟨0,0,PMF.pure none⟩

section Circuit
variable (C : Circuit) (L : Implementation C) (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (R : PublicStop.Rule) (n : ℕ) (i : Fin ((ProtocolGrid.schedule K f).copies.count n))
  (negate : Bool) (positive : 1 ≤ n) (saved : Transcript → List (Bits (F.width n)))

private abbrev protocol := R.protocol (ProtocolGrid.schedule K f).copies.protocol
private abbrev terminal := Position C (protocol K f R) n
private abbrev actual := run C (protocol K f R) n (R.valid n)
private abbrev ix := index C (protocol K f R) n (R.valid n)

def beforeKey (p : terminal C K f R n) : List (Bits (F.width n)) :=
  saved (p.transcript.take (PreKeyExecution.boundary (ProtocolGrid.schedule K f) n i))

def measure : Option (terminal C K f R n) → Measurement (F.width n)
  | none => skipped _
  | some p => match SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p with
    | none => skipped _
    | some D =>
      if unlistedDigest D (beforeKey C K f R n i saved p) then
        let row := ofUnitary C (protocol K f R) n p negate (L.implement p.transcript p.control)
          (L.initialized p.transcript p.control)
        ⟨D.probability negate false - D.probability negate true,
          ((localTest C (protocol K f R) n p).challengeState (protocol K f R) n false).trace.re,
          wordLaw D row.gates positive⟩
      else skipped _

private abbrev M := measure C L K f R n i negate positive saved

def selectedGap : ℝ := ∑ j, ProverResponseLaw.prefixWeight (actual C K f R n) (ix C K f R n) j *
  (M C L K f R n i negate positive saved ((ix C K f R n) j).val).gap

def selectedVerifiedMass : ℝ := ∑ j, ProverResponseLaw.prefixWeight (actual C K f R n) (ix C K f R n) j *
  (M C L K f R n i negate positive saved ((ix C K f R n) j).val).verified

def fairWords : PMF (Option (Bits (F.width n))) :=
  (actual C K f R n).bind fun p => (M C L K f R n i negate positive saved p).words

def forcedWords : PMF (Option (Bits (F.width n))) :=
  (BranchExecution.forcedRun (ProtocolGrid.schedule K f) n i R C true).bind
    fun p => (M C L K f R n i negate positive saved p).words

theorem row_bounds (p : Option (terminal C K f R n)) :
    let m := M C L K f R n i negate positive saved p
    0 ≤ m.verified ∧ 4*m.gap^2 ≤ m.verified * ((m.words.map Option.isSome) true).toReal := by
  cases p with
  | none => simp [M,measure,skipped]
  | some p =>
    cases parsed : SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p with
    | none => simp [M,measure,skipped,parsed]
    | some D =>
      by_cases h : unlistedDigest D (beforeKey C K f R n i saved p)
      · simp only [M,measure,parsed,h,ite_true,wordLaw_success]
        let g := ofUnitary C (protocol K f R) n p negate (L.implement p.transcript p.control)
          (L.initialized p.transcript p.control)
        exact ⟨Row.verifiedMass_nonneg (A := ProtocolGrid.schedule K f) (R := R) (test := localTest C (protocol K f R) n p) (n := n),
          D.squared_gap_le_transition g.gates negate g.compression⟩
      · simp [M,measure,skipped,parsed,h]

/-- Average signed gaps over the actual classical outcomes of a finite run.
The word experiment is run on the retained post-measurement state of each outcome. -/
theorem Measurement.weighted {X : Type} {k width : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (m : X → Measurement width)
    (rows : ∀ p ∈ μ.support, 0 ≤ (m p).verified ∧
      4*(m p).gap^2 ≤ (m p).verified * (((m p).words.map Option.isSome) true).toReal) :
    4*(∑ j, ProverResponseLaw.prefixWeight μ e j * (m (e j).val).gap)^2 ≤
      (∑ j, ProverResponseLaw.prefixWeight μ e j * (m (e j).val).verified) *
        ((((μ.bind fun p => (m p).words).map Option.isSome) true).toReal) := by
  rw [PMF.map_bind,ProverResponseLaw.Sectors.bind_support _ e,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
    exact SenderCollision.weighted_square _ _ _ _ (fun _ => ENNReal.toReal_nonneg)
      (fun j => (rows _ (e j).property).1) (fun _ => ENNReal.toReal_nonneg)
      (fun j => (rows _ (e j).property).2)
  · exact fun j _ => ENNReal.mul_ne_top (μ.apply_ne_top _) (((m _).words.map Option.isSome).apply_ne_top _)

theorem fair_gap :
    4*(selectedGap C L K f R n i negate positive saved)^2 ≤
      selectedVerifiedMass C L K f R n i negate positive saved *
        (((fairWords C L K f R n i negate positive saved).map Option.isSome) true).toReal := by
  exact Measurement.weighted _ (ix C K f R n) (M C L K f R n i negate positive saved)
    (fun p _ => row_bounds C L K f R n i negate positive saved p)

theorem parse_transcript {p : terminal C K f R n}
    {D : Row (ProtocolGrid.schedule K f) R n i (localTest C (protocol K f R) n p)}
    (h : SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p = some D) :
    p.transcript = D.transcript := by
  unfold SecondReadout.parse at h
  split at h <;> first | contradiction | skip
  split at h <;> first | contradiction | skip
  split at h <;> first | contradiction | skip
  cases h
  rfl

theorem measured_fresh {p : terminal C K f R n} {x : Bits (F.width n)}
    (hit : some x ∈ (measure C L K f R n i negate positive saved (some p)).words.support) :
    ∃ D : Row (ProtocolGrid.schedule K f) R n i (localTest C (protocol K f R) n p),
      SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p = some D ∧ publicWord D positive = some x ∧
      x ∉ beforeKey C K f R n i saved p ∧ F.targetHashGame.hash n (key D) x = D.head.hash := by
  cases h : SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p with
  | none => simp [measure,h,skipped] at hit
  | some D =>
    by_cases outside : unlistedDigest D (beforeKey C K f R n i saved p)
    · simp only [measure,h,outside,ite_true] at hit
      have facts := wordLaw_fresh D _ positive outside hit
      exact ⟨D,rfl,facts.1,facts.2.1,facts.2.2.1⟩
    · simp [measure,h,outside,skipped] at hit

theorem fair_word_atom (normal : (ProtocolGrid.schedule K f).normal n = true) (x : Bits (F.width n)) :
    fairWords C L K f R n i negate positive saved (some x) =
      (1/2 : ℝ≥0∞) * forcedWords C L K f R n i negate positive saved (some x) := by
  apply BranchExecution.fair_second_bind (ProtocolGrid.schedule K f) n i R C normal
    (fun p => (M C L K f R n i negate positive saved p).words) x rfl
  intro p _ supported
  cases h : SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p with
  | none => simp [M,measure,h,skipped] at supported
  | some D =>
    have tr := parse_transcript C K f R n i h
    exact ⟨D.head,tr ▸ D.header,D.second⟩

/-- A word in the forced output is fresh on the actual pre-key prefix of a
supported execution and hashes to the observed digest with the actual receiver tape. -/
theorem forced_fresh (x : Bits (F.width n))
    (observed : some x ∈ (forcedWords C L K f R n i negate positive saved).support) :
    ∃ (p : terminal C K f R n)
      (D : Row (ProtocolGrid.schedule K f) R n i (localTest C (protocol K f R) n p)),
      some p ∈ (BranchExecution.forcedRun (ProtocolGrid.schedule K f) n i R C true).support ∧
      SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p = some D ∧
      publicWord D positive = some x ∧ x ∉ beforeKey C K f R n i saved p ∧
      F.targetHashGame.hash n (key D) x = D.head.hash ∧
      D.head.key = ((ProtocolGrid.schedule K f).setup n).key ((ProtocolGrid.schedule K f).copies.receiverTape n p.tape i) := by
  obtain ⟨o,reached,word⟩ := (PMF.mem_support_bind_iff _ _ _).mp observed
  rcases o with _ | p
  · simp [M,measure,skipped] at word
  · cases parsed : SecondReadout.parse (ProtocolGrid.schedule K f) R C n i p with
    | none => simp [M,measure,skipped,parsed] at word
    | some D =>
      by_cases outside : unlistedDigest D (beforeKey C K f R n i saved p)
      · simp only [M,measure,parsed,outside,ite_true] at word
        have facts := wordLaw_fresh D _ positive outside word
        have live : some p ∈ (actual C K f R n).support := by
          rw [actual,BranchExecution.fair_run]
          exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨true,by simp,reached⟩
        have header := D.header
        rw [← parse_transcript C K f R n i parsed] at header
        exact ⟨p,D,reached,parsed,facts.1,facts.2.1,facts.2.2.1,
          SenderKey.header_key C _ n i R D.normal ((reached_iff_support _ _ _ _ _ _).mpr live) header⟩
      · simp [M,measure,skipped,parsed,outside] at word

/-- Both probabilities retain aborted runs, so the factor also holds for
the total probability of physically obtaining a word. -/
theorem forced_gap (normal : (ProtocolGrid.schedule K f).normal n = true) :
    4*(selectedGap C L K f R n i negate positive saved)^2 ≤
      selectedVerifiedMass C L K f R n i negate positive saved *
        ((((forcedWords C L K f R n i negate positive saved).map Option.isSome) true).toReal / 2) := by
  have atoms := fair_word_atom C L K f R n i negate positive saved normal
  have success (μ : PMF (Option (Bits (F.width n)))) :
      (μ.map Option.isSome) true = ∑ x, μ (some x) := by
    rw [PMF.map_apply,tsum_fintype,Fintype.sum_option]
    simp
  have h := fair_gap C L K f R n i negate positive saved
  rw [success] at h ⊢
  rw [show (∑ x, fairWords C L K f R n i negate positive saved (some x)) =
      (1/2 : ℝ≥0∞) * ∑ x, forcedWords C L K f R n i negate positive saved (some x) by
        simp only [atoms,Finset.mul_sum],ENNReal.toReal_mul] at h
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h
  simpa only [div_eq_mul_inv,one_mul,mul_comm (2 : ℝ)⁻¹] using h

end Circuit
end
end OwfCommit.SenderUnlisted
