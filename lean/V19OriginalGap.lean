import V19MarkedDecomposition

/-! Recover the original sender's whole opening gap from its native share
experiments, with no private recording inserted. -/
namespace OwfCommit.V19OriginalGap

open NativeSenderOpening TwoPhaseCommitment CompilerTarget V19MarkedDecomposition
open V19PrivateStopping V19KeyInjection
open scoped Classical ENNReal
noncomputable section

variable {C : Circuit} (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (negate : Bool) (normal : A.normal n = true)
private abbrev P := R.protocol A.copies.protocol
private abbrev Native := V19FirstHitContinuation.Native (C := C) A n R

/-- Apply the canonical selected-share test to the actual sender state.
An aborted run contributes zero in both challenges. -/
def terminal (component : Fin (A.componentsPred n+1)) (b : Bool) :
    Option (Native (C := C) A n R) → PMF Bool
  | none => PMF.pure false
  | some p => nativeTest A n R negate normal component p b

/-- Run the actual sender to completion before scoring the selected share. -/
def ordinaryTest (component : Fin (A.componentsPred n+1)) (b : Bool) : PMF Bool :=
  (run C (P A R) n (R.valid n)).bind (terminal A n R negate normal component b)

private theorem point_sum (p : Option (Native (C := C) A n R)) :
    (∑ j : Fin (A.componentsPred n+1),
      (((terminal A n R negate normal j false p) true).toReal -
        ((terminal A n R negate normal j true p) true).toReal)) =
    orient negate ((endTest C (P A R) n p).signedGap (P A R) n) := by
  cases p with
  | none =>
    let t := endTest C (P A R) n none
    have zero (b : Bool) : t.challengeState (P A R) n b = 0 := by
      ext i j : 1
      have state : t.state i j = 0 := rfl
      simp [OpeningTest.challengeState,state]
    have signed : (endTest C (P A R) n none).signedGap (P A R) n = 0 := by
      change t.signedGap (P A R) n = _
      simp [OpeningTest.signedGap,zero]
    rw [signed]
    simp [terminal,orient]
  | some p =>
    let t := localTest C (P A R) n p
    let bs := A.copies.honestOpening.shareLabels t n
    have length : bs.length = A.componentsPred n+1 := by
      rw [HonestOpeningRealization.shareLabels_length]
      change (if A.normal n then A.componentsPred n+1 else 1) = _
      rw [ite_eq_left normal]
    let e : Fin bs.length ≃ Fin (A.componentsPred n+1) := finCongr length
    let score := fun j b => OpeningHybrid.probability (nativeTest A n R negate normal j p b)
    have replace (i : Fin bs.length) (b : Bool) :
        score (e i) b = OpeningHybrid.probability (OpeningHybrid.share t (P A R) n bs negate i b) := by
      unfold score nativeTest
      congr 2
    have parity (a : Fin t.dim) (valid : (P A R).verify n (t.transcript a) (t.bit a) (t.witness a) = true) :
        t.bit a = XorHybrid.parityLabel bs a :=
      A.copies.honestOpening.parity_of_valid t n a ((Bool.and_eq_true_iff.mp valid).2)
    have gap := t.signedGap_eq_shareGapSum (P A R) n bs parity
    have local_sum : (∑ j : Fin (A.componentsPred n+1), (score j false - score j true)) =
        orient negate (t.signedGap (P A R) n) := by
      calc
        _ = ∑ i : Fin bs.length, (score (e i) false - score (e i) true) :=
          (e.sum_comp (fun j => score j false - score j true)).symm
        _ = orient negate (t.shareGapSum (P A R) n bs) := by
          simp only [replace]
          exact OpeningHybrid.share_sum t (P A R) n bs negate
        _ = _ := congrArg (orient negate) gap.symm
    simpa only [terminal,endTest,score,OpeningHybrid.probability] using local_sum

private theorem difference_weighted {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (q r : X → PMF Bool) :
    ((μ.bind q) true).toReal - ((μ.bind r) true).toReal =
      ∑ i, ProverResponseLaw.prefixWeight μ e i *
        (((q (e i).val) true).toReal - ((r (e i).val) true).toReal) := by
  rw [ProverResponseLaw.Sectors.bind_support μ e,ProverResponseLaw.Sectors.bind_support μ e,
    ENNReal.toReal_sum, ENNReal.toReal_sum]
  · simp only [ProverResponseLaw.prefixWeight,ENNReal.toReal_mul,mul_sub,Finset.sum_sub_distrib]
  · exact fun i _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((r _).apply_ne_top _)
  · exact fun i _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((q _).apply_ne_top _)

private theorem mixed_signedGap :
    (test C (P A R) n (R.valid n)).signedGap (P A R) n =
      ∑ j, ProverResponseLaw.prefixWeight (run C (P A R) n (R.valid n)) (index C (P A R) n (R.valid n)) j *
        ((endTest C (P A R) n ((index C (P A R) n (R.valid n)) j).val).signedGap (P A R) n) := by
  let μ := run C (P A R) n (R.valid n)
  let e := index C (P A R) n (R.valid n)
  let t := test C (P A R) n (R.valid n)
  change OpeningMixture.score t (P A R) n false - OpeningMixture.score t (P A R) n true =
    ∑ j, ProverResponseLaw.prefixWeight μ e j *
      (OpeningMixture.score (endTest C (P A R) n (e j).val) (P A R) n false -
        OpeningMixture.score (endTest C (P A R) n (e j).val) (P A R) n true)
  rw [score_test,score_test,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm

/-- Summing the original per-component native experiments gives the signed
opening gap of the actual mixed sender test, with the requested orientation. -/
theorem ordinary_sum :
    (∑ component : Fin (A.componentsPred n+1),
      (((ordinaryTest (C := C) A n R negate normal component false) true).toReal -
        ((ordinaryTest (C := C) A n R negate normal component true) true).toReal)) =
      orient negate ((test C (P A R) n (R.valid n)).signedGap (P A R) n) := by
  let μ := run C (P A R) n (R.valid n)
  let e := index C (P A R) n (R.valid n)
  have expanded (i : Fin (A.componentsPred n+1)) :
      ((ordinaryTest (C := C) A n R negate normal i false) true).toReal -
        ((ordinaryTest (C := C) A n R negate normal i true) true).toReal =
      ∑ j, ProverResponseLaw.prefixWeight μ e j *
        (((terminal A n R negate normal i false (e j).val) true).toReal -
          ((terminal A n R negate normal i true (e j).val) true).toReal) :=
    difference_weighted μ e _ _
  simp_rw [expanded]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [point_sum A n R negate normal]
  rw [mixed_signedGap (C := C) A n R]
  cases negate <;> simp [orient,Finset.sum_neg_distrib,μ,e]

/-- The same terminal function scores the recorded endpoint after the
sender's physical position is recovered from the frozen snapshot. -/
theorem frozenTest_eq (D : Recording C) (choose : Predicate D A n)
    (component : Fin (A.componentsPred n+1)) (b : Bool) :
    frozenTest D A n R choose negate normal component b =
      (PMF.uniformOfFintype (Tape A n)).bind fun tape =>
        (V19RecordedFirstHit.run D A n R choose tape ((P A R).rounds n) (componentActive A n component)).bind
          (terminal A n R negate normal component b ∘ V19RecordedFirstHit.senderPosition D A n R tape) := by
  rw [frozenTest,V19NoHitGap.score,V19RecordedFirstHit.fairRun,PMF.bind_bind]
  congr 1
  funext tape
  congr 1
  funext s
  cases h : s.row
  · simp [Function.comp_apply,V19RecordedFirstHit.senderPosition,h,terminal]
  · simp only [Function.comp_apply,V19RecordedFirstHit.senderPosition,h,Option.map_some,terminal]
    rfl

end
end OwfCommit.V19OriginalGap
