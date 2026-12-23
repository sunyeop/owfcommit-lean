import V19CaptureStep
import V19OriginalGap

/-! The ordinary and first-hit share tests differ exactly by the physical
captures in the selected threshold component. -/
namespace OwfCommit.V19ComponentTransfer

open NativeSenderOpening RecorderInstrument TwoPhaseCommitment V19KeyInjection
open V19MarkedDecomposition V19PrivateStopping V19RecordingTransfer
open scoped Classical ENNReal

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ) {W : ℕ} [NeZero W]
private abbrev A := V19Grid.schedule K f
private abbrev R := V19Abort.rule K f
private abbrev P := (R K f).protocol (A K f).copies.protocol
private abbrev horizon := (P K f).rounds n

variable {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((A K f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n))) (component : Fin ((A K f).componentsPred n+1))

private abbrev active := componentActive (A K f) n component
private abbrev D := V19ScheduledRecorder.selectedRecording (W := W) (A K f) n plan decode (active K f n component)
private abbrev copy (j : Fin ((A K f).repetitionsPred n+1)) := componentCopies (A K f) n component j
private abbrev tick (j : Fin ((A K f).repetitionsPred n+1)) :=
  V19PreKeyExecution.boundary (A K f) n (copy K f n component j)

variable (choose : Predicate (D K f n plan decode component (W := W)) (A K f) n)
  (negate : Bool) (normal : (A K f).normal n = true)

private abbrev terminal (b : Bool) := V19OriginalGap.terminal (C := C) (A K f) n (R K f) negate normal component b
private abbrev prob (p : PMF Bool) : ℝ := (p true).toReal
private abbrev native (tape : Tape (A K f) n) (b : Bool) (j : ℕ) :=
  pendingOrdinary (D K f n plan decode component (W := W)) (A K f) n (R K f) tape
    (terminal K f n component negate normal b) (horizon K f n) j
private abbrev prior (tape : Tape (A K f) n) (j : ℕ) :=
  (pruned (D K f n plan decode component (W := W)) (A K f) n (R K f) choose tape (active K f n component)).run j

/-- The two scores use the same pending mass. On the second path we sample
the recorder's actual posterior before running the native suffix. -/
def challengeLoss (tape : Tape (A K f) n) (j : Fin ((A K f).repetitionsPred n+1)) (b : Bool) : ℝ :=
  let cut := tick K f n component j
  let μ := prior K f n plan decode component choose tape cut
  let score := native K f n plan decode component negate normal tape b cut
  prob (μ.bind score) - prob (μ.bind fun row =>
    (V19PendingArrival.capture (W := W) (A K f) n plan decode (active K f n component)
      (copy K f n component j) row).bind score)

/-- Signed change in the guessing probability on one physical capture. -/
def fixedLoss (tape : Tape (A K f) n) (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  (challengeLoss K f n plan decode component choose negate normal tape j false -
    challengeLoss K f n plan decode component choose negate normal tape j true) / 2

/-- Average over the actual receiver tape, using the original probabilities
of pending histories and zero contribution from already stopped rows. -/
def guessingLoss (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  ∑ tape : Tape (A K f) n, ((PMF.uniformOfFintype (Tape (A K f) n)) tape).toReal *
    fixedLoss K f n plan decode component choose negate normal tape j

private theorem eligible (j : Fin ((A K f).repetitionsPred n+1)) :
    active K f n component (copy K f n component j) = true := by
  change decide ((((A K f).copies.pair n) (((A K f).copies.pair n).symm (component,j))).1 = component) = true
  apply decide_eq_true
  exact congrArg Prod.fst (((A K f).copies.pair n).apply_symm_apply (component,j))

private theorem keyClock_injective : Function.Injective (tick K f n component) := by
  intro a b equal
  apply (componentCopies (A K f) n component).injective
  apply Fin.ext
  change (copy K f n component a).val * (A K f).copies.span n + (A K f).firstRounds n =
    (copy K f n component b).val * (A K f).copies.span n + (A K f).firstRounds n at equal
  have same := Nat.add_right_cancel equal
  exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) same

private def clocks : Fin ((A K f).repetitionsPred n+1) ↪ ℕ :=
  ⟨tick K f n component,keyClock_injective K f n component⟩

private theorem clock_fits (normal : (A K f).normal n = true) (i : Fin ((A K f).copies.count n)) :
    V19PreKeyExecution.boundary (A K f) n i < horizon K f n := by
  have count : horizon K f n = (A K f).copies.count n*(A K f).copies.span n := by
    change (if (A K f).normal n then (A K f).copies.count n*(A K f).copies.span n else 1) = _
    simp [normal]
  rw [count]
  change i.val*(A K f).copies.span n+(A K f).firstRounds n < _
  have room : (A K f).firstRounds n < (A K f).copies.span n := by
    change (A K f).firstRounds n < (A K f).firstRounds n+3+(A K f).secondRounds n+1
    omega
  calc
    _ < i.val*(A K f).copies.span n+(A K f).copies.span n := Nat.add_lt_add_left room _
    _ = (i.val+1)*(A K f).copies.span n := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ i.isLt

private theorem clock_off (j : ℕ) (missing : j ∉ Finset.univ.map (clocks K f n component)) :
    (scheduled (A K f) n (j+1)).any (active K f n component) = false := by
  cases here : scheduled (A K f) n (j+1) with
  | none => rfl
  | some i =>
    change active K f n component i = false
    apply Bool.eq_false_iff.mpr
    intro on
    have belongs : ((A K f).copies.pair n i).1 = component := of_decide_eq_true on
    let rep := ((A K f).copies.pair n i).2
    have copyEq : copy K f n component rep = i := by
      apply ((A K f).copies.pair n).injective
      change (A K f).copies.pair n (((A K f).copies.pair n).symm (component,rep)) = _
      rw [Equiv.apply_symm_apply]
      exact Prod.ext belongs.symm rfl
    have time := Nat.succ.inj (scheduled_some (A K f) n here)
    apply missing
    refine Finset.mem_map.mpr ⟨rep,Finset.mem_univ _,?_⟩
    change V19PreKeyExecution.boundary (A K f) n (copy K f n component rep) = j
    rw [copyEq]
    exact time

private abbrev clockLoss (tape : Tape (A K f) n) (b : Bool) (j : ℕ) :=
  pendingLoss (D K f n plan decode component (W := W)) (A K f) n (R K f) choose (active K f n component) tape
    (terminal K f n component negate normal b) (horizon K f n) j

private theorem loss_at (tape : Tape (A K f) n) (j : Fin ((A K f).repetitionsPred n+1)) (b : Bool) :
    clockLoss K f n plan decode component choose negate normal tape b (tick K f n component j) =
      challengeLoss K f n plan decode component choose negate normal tape j b := by
  let cut := tick K f n component j
  let term := terminal (C := C) K f n component negate normal b
  have score : pendingCapture (D K f n plan decode component (W := W)) (A K f) n (R K f) tape term
      (horizon K f n) cut = fun p =>
      (V19PendingArrival.capture (W := W) (A K f) n plan decode (active K f n component)
        (copy K f n component j) p).bind (native K f n plan decode component negate normal tape b cut) := by
    exact funext (V19CaptureStep.capture_score K f n (active K f n component) tape term (horizon K f n)
      plan decode (copy K f n component j) (eligible K f n component j))
  unfold clockLoss challengeLoss
  rw [V19CaptureStep.captured_loss K f n (active K f n component) tape normal term (horizon K f n) plan decode choose,
    score]

private abbrev fixedOrdinary (tape : Tape (A K f) n) (b : Bool) : PMF Bool :=
  ((V19SenderPreKey.onTape C (P K f) n ((R K f).valid n) tape).run (horizon K f n)).bind
    (terminal K f n component negate normal b)

private abbrev fixedFrozen (tape : Tape (A K f) n) (b : Bool) : PMF Bool :=
  (V19RecordedFirstHit.run (D K f n plan decode component (W := W)) (A K f) n (R K f) choose tape
    (horizon K f n) (active K f n component)).bind
      (terminal K f n component negate normal b ∘ V19RecordedFirstHit.senderPosition
        (D K f n plan decode component (W := W)) (A K f) n (R K f) tape)

private theorem fixed_difference (tape : Tape (A K f) n) :
    (prob (fixedOrdinary (C := C) K f n component negate normal tape false) -
      prob (fixedOrdinary (C := C) K f n component negate normal tape true)) -
    (prob (fixedFrozen K f n plan decode component choose negate normal tape false) -
      prob (fixedFrozen K f n plan decode component choose negate normal tape true)) =
      2 * ∑ j, fixedLoss K f n plan decode component choose negate normal tape j := by
  let cost := fun j => clockLoss K f n plan decode component choose negate normal tape false j -
    clockLoss K f n plan decode component choose negate normal tape true j
  have incl : Finset.univ.map (clocks K f n component) ⊆ Finset.range (horizon K f n) := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_range.mpr (clock_fits K f n normal (copy K f n component j))
  have zero (k : ℕ) (hk : k ∉ Finset.univ.map (clocks K f n component)) : cost k = 0 := by
    have off := clock_off K f n component k hk
    unfold cost clockLoss
    rw [V19CaptureStep.loss_off K f n (active K f n component) tape normal
      (terminal K f n component negate normal false) (horizon K f n) plan decode choose k off,
      V19CaptureStep.loss_off K f n (active K f n component) tape normal
        (terminal K f n component negate normal true) (horizon K f n) plan decode choose k off]
    simp
  calc
    _ = ∑ k ∈ Finset.range (horizon K f n), cost k :=
      telescoping_gap (D K f n plan decode component (W := W)) (A K f) n (R K f) choose
        (active K f n component) tape (horizon K f n) (terminal K f n component negate normal)
    _ = ∑ k ∈ Finset.univ.map (clocks K f n component), cost k :=
      (Finset.sum_subset incl (fun k _ hk => zero k hk)).symm
    _ = 2 * ∑ j, fixedLoss K f n plan decode component choose negate normal tape j := by
      rw [Finset.sum_map,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change cost (tick K f n component j) = 2 * fixedLoss K f n plan decode component choose negate normal tape j
      unfold cost fixedLoss
      rw [loss_at K f n plan decode component choose negate normal tape j false,
        loss_at K f n plan decode component choose negate normal tape j true]
      ring

private theorem sum_prob (score : Tape (A K f) n → PMF Bool) :
    prob ((PMF.uniformOfFintype (Tape (A K f) n)).bind score) =
      ∑ t, ((PMF.uniformOfFintype (Tape (A K f) n)) t).toReal * prob (score t) := by
  unfold prob
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro t _
    exact ENNReal.mul_ne_top ((PMF.uniformOfFintype (Tape (A K f) n)).apply_ne_top t) ((score t).apply_ne_top true)

private theorem ordinary_mixture (b : Bool) :
    V19OriginalGap.ordinaryTest (C := C) (A K f) n (R K f) negate normal component b =
      (PMF.uniformOfFintype (Tape (A K f) n)).bind (fun t => fixedOrdinary (C := C) K f n component negate normal t b) := by
  unfold V19OriginalGap.ordinaryTest NativeSenderOpening.run
  rw [V19SenderPreKey.run_mixture,PMF.bind_bind]
  rfl

/-- The original native component gap is the actual frozen component gap
plus twice the signed guessing loss of its physical captures. -/
theorem ordinaryStopped :
    prob (V19OriginalGap.ordinaryTest (C := C) (A K f) n (R K f) negate normal component false) -
      prob (V19OriginalGap.ordinaryTest (C := C) (A K f) n (R K f) negate normal component true) =
    (prob (frozenTest (D K f n plan decode component (W := W)) (A K f) n (R K f) choose negate normal component false) -
      prob (frozenTest (D K f n plan decode component (W := W)) (A K f) n (R K f) choose negate normal component true)) +
      2 * ∑ j, guessingLoss K f n plan decode component choose negate normal j := by
  have frozen_mixture (b : Bool) :
      frozenTest (D K f n plan decode component (W := W)) (A K f) n (R K f) choose negate normal component b =
        (PMF.uniformOfFintype (Tape (A K f) n)).bind (fun t => fixedFrozen K f n plan decode component choose negate normal t b) :=
    V19OriginalGap.frozenTest_eq (A K f) n (R K f) negate normal _ choose component b
  let w : Tape (A K f) n → ℝ := fun r => ((PMF.uniformOfFintype (Tape (A K f) n)) r).toReal
  let orig := fixedOrdinary (C := C) K f n component negate normal
  let frozen := fixedFrozen K f n plan decode component choose negate normal
  have difference :
      (prob (V19OriginalGap.ordinaryTest (C := C) (A K f) n (R K f) negate normal component false) -
        prob (V19OriginalGap.ordinaryTest (C := C) (A K f) n (R K f) negate normal component true)) -
      (prob (frozenTest (D K f n plan decode component (W := W)) (A K f) n (R K f) choose negate normal component false) -
        prob (frozenTest (D K f n plan decode component (W := W)) (A K f) n (R K f) choose negate normal component true)) =
      2 * ∑ j, guessingLoss K f n plan decode component choose negate normal j := by
    calc
      _ = ∑ tape, w tape * ((prob (orig tape false) - prob (orig tape true)) -
          (prob (frozen tape false) - prob (frozen tape true))) := by
        simp only [ordinary_mixture,frozen_mixture,sum_prob,Finset.sum_sub_distrib,mul_sub,w,orig,frozen]
      _ = ∑ tape, w tape * (2 * ∑ j, fixedLoss K f n plan decode component choose negate normal tape j) := by
        apply Finset.sum_congr rfl
        intro tape _
        exact congrArg (w tape * ·) (fixed_difference K f n plan decode component choose negate normal tape)
      _ = 2 * ∑ tape, w tape * ∑ j, fixedLoss K f n plan decode component choose negate normal tape j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro tape _
        ring
      _ = _ := by
        unfold guessingLoss
        apply congrArg (2 * ·)
        simp only [w,Finset.mul_sum]
        rw [Finset.sum_comm]
  linarith only [difference]

end
end OwfCommit.V19ComponentTransfer
