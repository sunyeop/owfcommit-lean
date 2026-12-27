import OwfCommit.Recording.Coverage.RecordedFirstHit
import OwfCommit.Binding.CompilerOpeningHybrid
import OwfCommit.Recording.Coverage.PreKeyRecorder

/-! Contribution of complete, still-unmarked executions to the actual
sender's opening test. The dephasing of a single share costs at most half
of their original mass, with zero contribution from aborted records. -/
namespace OwfCommit.NoHitGap

open RecordedFirstHit PrivateStopping NativeSenderOpening TwoPhaseCommitment CompilerTarget
open scoped Classical ENNReal
noncomputable section

section Mixture
variable {X Y : Type} (μ : PMF X) (keep : X → Option Y) (q : Y → Bool → PMF Bool)

def score (b : Bool) : PMF Bool := μ.bind fun x => match keep x with
  | none => PMF.pure false
  | some y => q y b

private theorem oriented (b c : Bool)
    (rows : ∀ y, ((q y b) true).toReal ≤ ((q y c) true).toReal + 1/2) :
    ((score μ keep q b) true).toReal ≤ ((score μ keep q c) true).toReal +
      ((μ.map (Option.isSome ∘ keep)) true).toReal / 2 := by
  let reach (x : X) : ℝ≥0∞ := if (keep x).isSome then 1 else 0
  let a (x : X) (b : Bool) : ℝ≥0∞ := match keep x with
    | none => 0
    | some y => (q y b) true
  have as_sum (b : Bool) : (score μ keep q b) true = ∑' x, μ x * a x b := by
    rw [score,PMF.bind_apply]
    apply tsum_congr
    intro x
    cases h : keep x <;> simp [a,h]
  have reach_sum : ∑' x, μ x * reach x = (μ.map (Option.isSome ∘ keep)) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro x
    cases h : keep x <;> simp [reach,h]
  have bound (x : X) : a x b ≤ a x c + (1/2 : ℝ≥0∞)*reach x := by
    cases h : keep x with
    | none => simp [a,h,reach]
    | some y =>
      simp only [a,reach,h,Option.isSome_some,ite_true,mul_one]
      have p := ENNReal.ofReal_le_ofReal (rows y)
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
        ENNReal.ofReal_toReal ((q y b).apply_ne_top _),ENNReal.ofReal_toReal ((q y c).apply_ne_top _)] at p
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at p
      exact p
  have total : (score μ keep q b) true ≤ (score μ keep q c) true +
      (1/2 : ℝ≥0∞) * (μ.map (Option.isSome ∘ keep)) true := by
    rw [as_sum,as_sum,← reach_sum,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro x
    calc
      _ ≤ μ x * (a x c + (1/2 : ℝ≥0∞)*reach x) := mul_le_mul_right (bound x) _
      _ = _ := by rw [mul_add]; ac_rfl
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(score μ keep q c).apply_ne_top _,
    ENNReal.mul_ne_top (by norm_num) ((μ.map _).apply_ne_top _)⟩) total
  rw [ENNReal.toReal_add ((score μ keep q c).apply_ne_top _)
    (ENNReal.mul_ne_top (by norm_num) ((μ.map _).apply_ne_top _)),ENNReal.toReal_mul,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at hr
  linarith

theorem abs_gap (rows : ∀ y, |((q y false) true).toReal - ((q y true) true).toReal| ≤ 1/2) :
    |((score μ keep q false) true).toReal - ((score μ keep q true) true).toReal| ≤
      ((μ.map (Option.isSome ∘ keep)) true).toReal / 2 := by
  have left := oriented μ keep q false true fun y => by linarith [(abs_le.mp (rows y)).2]
  have right := oriented μ keep q true false fun y => by linarith [(abs_le.mp (rows y)).1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Mixture

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
private abbrev P := R.protocol A.copies.protocol

/-- The sender's opening test only reads its control, state and public
transcript. The hidden receiver tape may therefore be erased here. -/
def opening (p : PrivateStopping.Row D) : OpeningTest :=
  localTest C (P A R) n ⟨fun _ => false,p.transcript,p.control,p.state⟩

theorem opening_eq (p : PrivateStopping.Row D) (tape : KeyInjection.Tape A n) :
    opening D A n R p = localTest C (P A R) n ⟨tape,p.transcript,p.control,p.state⟩ := rfl

variable (choose : Predicate D A n)
  (bits : (p : PrivateStopping.Row D) → List (Fin (opening D A n R p).dim → Bool))
  (share : (p : PrivateStopping.Row D) → Fin (bits p).length) (negate : Bool)

def test (b : Bool) : PMF Bool :=
  score (RecordedFirstHit.fairRun D A n R choose) (pending D A n)
    (fun p mode => OpeningHybrid.share (opening D A n R p) (P A R) n (bits p) negate (share p) mode) b

theorem no_hit_gap (normal : A.normal n = true) :
    |((test D A n R choose bits share negate false) true).toReal -
      ((test D A n R choose bits share negate true) true).toReal| ≤ (1/2 : ℝ)^(A.copies.count n) / 2 := by
  apply (abs_gap _ _ _ (fun p => (OpeningHybrid.share_gap_half (opening D A n R p) (P A R) n
    (bits p) negate (share p)).trans (div_le_div_of_nonneg_right (OpeningHybrid.verified_trace _ _ _) (by norm_num)))).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have le := ENNReal.toReal_mono (by simp) (RecordedFirstHit.fairRun_noHit D A n R choose normal)
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_one] using le

/-- Select the actual XOR share belonging to the public threshold. All
other copies still run, but only repetitions at this threshold can stop
recording. -/
private abbrev labels (p : PrivateStopping.Row D) :=
  A.copies.honestOpening.shareLabels (opening D A n R p) n

private def index (normal : A.normal n = true) (component : Fin (A.componentsPred n+1))
    (p : PrivateStopping.Row D) : Fin (labels D A n R p).length :=
  ⟨component.val,by
    rw [labels,HonestOpeningRealization.shareLabels_length]
    change component.val < if A.normal n then A.componentsPred n + 1 else 1
    rw [ite_eq_left normal]
    exact component.isLt⟩

def componentTest (normal : A.normal n = true) (component : Fin (A.componentsPred n+1)) (b : Bool) : PMF Bool :=
  score (RecordedFirstHit.fairRun D A n R choose (componentActive A n component)) (pending D A n)
    (fun p mode => OpeningHybrid.share (opening D A n R p) (P A R) n
      (labels D A n R p) negate (index D A n R normal component p) mode) b

theorem component_gap (normal : A.normal n = true) (component : Fin (A.componentsPred n+1)) :
    |((componentTest D A n R choose negate normal component false) true).toReal -
      ((componentTest D A n R choose negate normal component true) true).toReal| ≤
      (1/2 : ℝ)^(A.repetitionsPred n+1) / 2 := by
  apply (abs_gap _ _ _ (fun p => (OpeningHybrid.share_gap_half (opening D A n R p) (P A R) n
    (labels D A n R p) negate (index D A n R normal component p)).trans
      (div_le_div_of_nonneg_right (OpeningHybrid.verified_trace _ _ _) (by norm_num)))).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have prob := RecordedFirstHit.fairRun_noHit_active D A n R choose (componentActive A n component) normal
  rw [componentActive_count] at prob
  have le := ENNReal.toReal_mono (by simp) prob
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_one] using le

section Native
open PublicHashKey RecorderInstrument
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {W : ℕ} [NeZero W] {Ω E L : Type} [Fintype Ω] [Fintype E] [Fintype L]
private abbrev S := ProtocolGrid.schedule I.wire f
variable (plan : Fin ((S I f).copies.count n) → Transcript → C.Control → Plan Ω E L C.memory)
  (wire : L → Message) (component : Fin ((S I f).componentsPred n+1))

private abbrev recorder :=
  PreKeyRecorder.selectedRecording (W := W) (S I f) n plan
    (fun a => InteractiveHashing.decodeBits (F.width n) (wire a)) (componentActive (S I f) n component)

/-- Use the actual earlier candidate strings from each selected stopped
instrument and the key read from the honest receiver's wire. The contribution
of live histories with no first hit is at most one half of the tail mass. -/
theorem scheduled_component_gap (normal : (S I f).normal n = true) :
    let D := recorder n I f plan wire component (W := W)
    let experiment := componentTest D (S I f) n R (PreKeyRecorder.choose I f n) negate normal component
    |(experiment false true).toReal - (experiment true true).toReal| ≤
      (1/2 : ℝ)^((S I f).repetitionsPred n+1) / 2 :=
  component_gap _ _ _ _ _ _ _ _

end Native
end
end OwfCommit.NoHitGap
