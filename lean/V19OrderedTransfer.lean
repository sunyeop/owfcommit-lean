import V19OrderedRecorder
import V19CaptureStep
import V19OriginalGap

/-! The actual frozen interaction changes the original score only at its
ordered private instruments. Source and root terms use the same pending
prefix, even if both instruments act during one exchange. -/
namespace OwfCommit.V19OrderedTransfer

open NativeSenderOpening PrefixExecution ProverInstruments TwoPhaseCommitment RecorderInstrument
open V19KeyInjection V19PrivateStopping V19RecordingTransfer V19OrderedRecorder
open scoped Classical ENNReal
noncomputable section

section ClockLoss

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)
  (terminal : Option (V19FirstHitContinuation.Native (C := C) A n R) → PMF Bool) (horizon : ℕ)

private abbrev P := R.protocol A.copies.protocol
private abbrev prob (q : PMF Bool) : ℝ := (q true).toReal
private abbrev μ (j : ℕ) := (pruned D A n R choose tape active).run j

private def finish (j : ℕ) (p : Row D) (out : Option (Emission D)) : PMF Bool :=
  (V19FirstHitContinuation.suffix A n R (j+1)
    (unfilteredPosition D A n R tape p out) (horizon-(j+1))).bind terminal

/-- Apply only the pre-send recording operation in this exchange, then the
native sender and its native continuation. -/
def afterSource (j : ℕ) : Option (Row D) → PMF Bool
  | none => PMF.pure false
  | some p => (emitBefore D j p).bind (finish D A n R tape terminal horizon j p)

/-- Signed acceptance change caused by the pre-send operation alone. -/
def sourceLoss (j : ℕ) : ℝ :=
  let prior := μ D A n R choose active tape j
  prob (prior.bind (pendingOrdinary D A n R tape terminal horizon j)) -
    prob (prior.bind (afterSource D A n R tape terminal horizon j))

/-- Signed acceptance change caused by the post-send operation, retaining
the actual packet and the state produced by the earlier operation. -/
def rootLoss (j : ℕ) : ℝ :=
  let prior := μ D A n R choose active tape j
  prob (prior.bind (afterSource D A n R tape terminal horizon j)) -
    prob (prior.bind (pendingCapture D A n R tape terminal horizon j))

theorem afterSource_eq_ordinary (j : ℕ) (p : Row D)
    (idle : (D.capture j p.transcript p.control p.memory).run p.state = PMF.pure (some ([],p.memory,p.state))) :
    afterSource D A n R tape terminal horizon j (some p) =
      pendingOrdinary D A n R tape terminal horizon j (some p) := by
  change (emitBefore D j p).bind (finish D A n R tape terminal horizon j p) =
    ((process C (P A R) n (R.valid n)).advance j (some ⟨tape,p.transcript,p.control,p.state⟩)).bind
      (fun q => (V19FirstHitContinuation.suffix A n R (j+1) q (horizon-(j+1))).bind terminal)
  simp only [emitBefore,idle,PMF.pure_bind,PMF.bind_map,Process.advance,process]
  congr 1
  funext out
  rcases out with _ | ⟨m,c,s⟩
  · rfl
  · let t := p.transcript ++ [(m,wire A n R tape p.transcript m)]
    let ending (q : Option (V19FirstHitContinuation.Native (C := C) A n R)) :=
      (V19FirstHitContinuation.suffix A n R (j+1) q (horizon-(j+1))).bind terminal
    change ending ((if R.valid n t then some (⟨t,c,s,p.memory⟩ : Row D) else none).map
        (fun q => ⟨tape,q.transcript,q.control,q.state⟩)) =
      ending (if R.valid n t then some ⟨tape,t,c,s⟩ else none)
    split <;> rfl

theorem afterSource_eq_captured (j : ℕ) (p : Row D) (idle : emit D j p = emitBefore D j p) :
    afterSource D A n R tape terminal horizon j (some p) =
      pendingCapture D A n R tape terminal horizon j (some p) := by
  change (emitBefore D j p).bind (finish D A n R tape terminal horizon j p) =
    (emit D j p).bind (finish D A n R tape terminal horizon j p)
  rw [idle]

/-- The source loss vanishes if the pre-send operation is idle. -/
theorem sourceLoss_zero (j : ℕ)
    (idle : ∀ p : Row D, (D.capture j p.transcript p.control p.memory).run p.state = PMF.pure (some ([],p.memory,p.state))) :
    sourceLoss D A n R choose active tape terminal horizon j = 0 := by
  have equal : afterSource D A n R tape terminal horizon j = pendingOrdinary D A n R tape terminal horizon j := by
    funext o
    rcases o with _ | p
    · rfl
    · exact afterSource_eq_ordinary D A n R tape terminal horizon j p (idle p)
  unfold sourceLoss
  rw [equal,sub_self]

/-- The root loss vanishes if the post-send operation is idle. -/
theorem rootLoss_zero (j : ℕ) (idle : ∀ p : Row D, emit D j p = emitBefore D j p) :
    rootLoss D A n R choose active tape terminal horizon j = 0 := by
  have equal : afterSource D A n R tape terminal horizon j = pendingCapture D A n R tape terminal horizon j := by
    funext o
    rcases o with _ | p
    · rfl
    · exact afterSource_eq_captured D A n R tape terminal horizon j p (idle p)
  unfold rootLoss
  rw [equal,sub_self]

end ClockLoss

section Grid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ)
private abbrev A := V19Grid.schedule K f
private abbrev R := V19Abort.rule K f
private abbrev native := V19FirstHitContinuation.Native (C := C) (A K f) n (R K f)

variable (D : Recording C) (choose : Predicate D (A K f) n) (active : Active (A K f) n)
  (tape : Tape (A K f) n) (normal : (A K f).normal n = true)
  (terminal : Option (native (C := C) K f n) → PMF Bool) (horizon : ℕ)

include normal in
/-- The actual grammar has already removed the malformed packet branch.
There is no additional loss from storing or reading a first-hit mark. -/
theorem pendingLoss_eq (j : ℕ) :
    pendingLoss D (A K f) n (R K f) choose active tape terminal horizon j =
      sourceLoss D (A K f) n (R K f) choose active tape terminal horizon j +
        rootLoss D (A K f) n (R K f) choose active tape terminal horizon j := by
  let μ := (pruned D (A K f) n (R K f) choose tape active).run j
  let sub := pendingRecorded D (A K f) n (R K f) choose active tape terminal horizon j
  let phys := pendingCapture D (A K f) n (R K f) tape terminal horizon j
  have emits : μ.bind sub = μ.bind phys := by
    rw [← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
    apply congrArg (PMF.bindOnSupport μ)
    funext o hs
    rcases o with _ | p
    · rfl
    · exact V19CaptureStep.pending_recorded K f n D choose active tape normal terminal horizon j p
        (V19PendingPrefix.supported D (A K f) n (R K f) choose active tape j hs).1
  unfold pendingLoss sourceLoss rootLoss
  change prob _ - prob (μ.bind sub) = (prob _ - prob _) + (prob _ - prob (μ.bind phys))
  rw [emits]
  ring

include normal in
/-- Exact signed difference at fixed receiver tape, prior to restricting the
summands to their source and root clocks. -/
theorem fixed_clock_difference (test : Bool → Option (native (C := C) K f n) → PMF Bool) :
    let P := (R K f).protocol (A K f).copies.protocol
    let original := fun b => prob (((V19SenderPreKey.onTape C P n ((R K f).valid n) tape).run horizon).bind (test b))
    let frozen := fun b => prob ((V19RecordedFirstHit.run D (A K f) n (R K f) choose tape horizon active).bind
      (test b ∘ V19RecordedFirstHit.senderPosition D (A K f) n (R K f) tape))
    (original false - original true) - (frozen false - frozen true) =
      (∑ j ∈ Finset.range horizon, (sourceLoss D (A K f) n (R K f) choose active tape (test false) horizon j -
        sourceLoss D (A K f) n (R K f) choose active tape (test true) horizon j)) +
      ∑ j ∈ Finset.range horizon, (rootLoss D (A K f) n (R K f) choose active tape (test false) horizon j -
        rootLoss D (A K f) n (R K f) choose active tape (test true) horizon j) := by
  dsimp only
  rw [telescoping_gap D (A K f) n (R K f) choose active tape horizon test, ← Finset.sum_add_distrib]
  simp_rw [pendingLoss_eq K f n D choose active tape normal]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Grid

private theorem sparse_sum {J : Type} [Fintype J] (embed : J ↪ ℕ) (N : ℕ) (loss : ℕ → ℝ)
    (inside : ∀ j, embed j < N) (zero : ∀ j, j ∉ Finset.univ.map embed → loss j = 0) :
    (∑ j ∈ Finset.range N, loss j) = ∑ j, loss (embed j) := by
  have inclusion : Finset.univ.map embed ⊆ Finset.range N := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr (inside i)
  rw [← Finset.sum_subset inclusion (fun j _ notIn => zero j notIn),Finset.sum_map]

private theorem mixed_difference {X : Type} [Fintype X] (u : PMF X) (q r : X → Bool → PMF Bool) :
    (prob (u.bind (fun x => q x false)) - prob (u.bind (fun x => q x true))) -
      (prob (u.bind (fun x => r x false)) - prob (u.bind (fun x => r x true))) =
      ∑ x, (u x).toReal * ((prob (q x false) - prob (q x true)) -
        (prob (r x false) - prob (r x true))) := by
  have average (v : X → PMF Bool) : prob (u.bind v) = ∑ x, (u x).toReal * prob (v x) := by
    rw [prob,PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
    · simp only [prob,ENNReal.toReal_mul]
    · exact fun x _ => ENNReal.mul_ne_top (u.apply_ne_top _) ((v _).apply_ne_top _)
  simp only [average,mul_sub,Finset.sum_sub_distrib]

section Component

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ) (normal : (A K f).normal n = true)
  (component : Fin ((A K f).componentsPred n+1))

private abbrev copies := V19MarkedDecomposition.componentCopies (A K f) n component
private abbrev mask := componentActive (A K f) n component
private abbrev clock := SourceClock.native K f n normal
private abbrev endAt := ((R K f).protocol (A K f).copies.protocol).rounds n

private def srcTicks : Fin ((A K f).repetitionsPred n+1) ↪ ℕ :=
  ⟨fun j => (clock K f n normal).tick (copies K f n component j), fun _ _ eq =>
    (copies K f n component).injective (SourceClock.injective (A K f) n (clock K f n normal) eq)⟩

private theorem mask_injective : Function.Injective (V19PreKeyExecution.boundary (A K f) n) := by
  intro i j equal
  apply Fin.ext
  change i.val*(A K f).copies.span n+(A K f).firstRounds n =
    j.val*(A K f).copies.span n+(A K f).firstRounds n at equal
  exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) (Nat.add_right_cancel equal)

private def rootTicks : Fin ((A K f).repetitionsPred n+1) ↪ ℕ :=
  ⟨fun j => V19PreKeyExecution.boundary (A K f) n (copies K f n component j), fun _ _ eq =>
    (copies K f n component).injective (mask_injective K f n eq)⟩

include normal in
private theorem mask_inside (i : Fin ((A K f).copies.count n)) :
    V19PreKeyExecution.boundary (A K f) n i < endAt K f n := by
  have count : endAt K f n = (A K f).copies.count n*(A K f).copies.span n := by
    change (if (A K f).normal n then (A K f).copies.count n*(A K f).copies.span n else 1) = _
    simp [normal]
  rw [count]
  exact (V19SourceClock.boundary_interval K f n normal i).2.2.trans_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt))

private theorem active_copy {i : Fin ((A K f).copies.count n)} (on : mask K f n component i = true) :
    ∃ j, copies K f n component j = i := by
  have eq : ((A K f).copies.pair n i).1 = component := of_decide_eq_true on
  refine ⟨((A K f).copies.pair n i).2, ?_⟩
  apply ((A K f).copies.pair n).injective
  change ((A K f).copies.pair n) (((A K f).copies.pair n).symm (component,((A K f).copies.pair n i).2)) = _
  rw [Equiv.apply_symm_apply]
  exact Prod.ext eq.symm rfl

private theorem source_off (j : ℕ) (outside : j ∉ Finset.univ.map (srcTicks K f n normal component)) :
    (sourceAt (A K f) n (clock K f n normal) j).any (mask K f n component) = false := by
  cases atClock : sourceAt (A K f) n (clock K f n normal) j with
  | none => rfl
  | some i =>
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨a,copy⟩ := active_copy K f n component on
    have eq := sourceAt_some (A K f) n (clock K f n normal) atClock
    apply outside
    refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,?_⟩
    change (clock K f n normal).tick (copies K f n component a) = j
    rw [copy,eq]

private theorem root_off (j : ℕ) (outside : j ∉ Finset.univ.map (rootTicks K f n component)) :
    (scheduled (A K f) n (j+1)).any (mask K f n component) = false := by
  cases atClock : scheduled (A K f) n (j+1) with
  | none => rfl
  | some i =>
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨a,copy⟩ := active_copy K f n component on
    have eq := Nat.succ.inj (scheduled_some (A K f) n atClock)
    apply outside
    refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,?_⟩
    change V19PreKeyExecution.boundary (A K f) n (copies K f n component a) = j
    rw [copy]
    exact eq

section Recorder

variable (D : Recording C)

/-- The pre-send operation is the identity outside the selected source clocks. -/
abbrev SourceIdle : Prop := ∀ j, (sourceAt (A K f) n (clock K f n normal) j).any (mask K f n component) = false →
  ∀ p : Row D, (D.capture j p.transcript p.control p.memory).run p.state = PMF.pure (some ([],p.memory,p.state))

/-- The post-send operation is the identity outside the selected root clocks. -/
abbrev RootIdle : Prop := ∀ j, (scheduled (A K f) n (j+1)).any (mask K f n component) = false →
  ∀ p : Row D, emit D j p = emitBefore D j p

variable (choose : Predicate D (A K f) n) (tape : Tape (A K f) n)
  (test : Bool → Option (native (C := C) K f n) → PMF Bool)

private abbrev sourceAtClock (b : Bool) := sourceLoss D
  (A K f) n (R K f) choose (mask K f n component) tape (test b) (endAt K f n)
private abbrev rootAtClock (b : Bool) := rootLoss D
  (A K f) n (R K f) choose (mask K f n component) tape (test b) (endAt K f n)

/-- Signed guessing loss from the physical pre-send source capture. -/
def fixedSourceLossFor (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  let tick := srcTicks K f n normal component j
  (sourceAtClock K f n component D choose tape test false tick -
    sourceAtClock K f n component D choose tape test true tick) / 2

/-- Signed guessing loss from the physical post-mask capture. -/
def fixedRootLossFor (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  let tick := rootTicks K f n component j
  (rootAtClock K f n component D choose tape test false tick -
    rootAtClock K f n component D choose tape test true tick) / 2

private abbrev fixedOrdinary (b : Bool) :=
  ((V19SenderPreKey.onTape C ((R K f).protocol (A K f).copies.protocol) n ((R K f).valid n) tape).run (endAt K f n)).bind (test b)
private abbrev fixedFrozen (b : Bool) :=
  (V19RecordedFirstHit.run D
    (A K f) n (R K f) choose tape (endAt K f n) (mask K f n component)).bind
      (test b ∘ V19RecordedFirstHit.senderPosition D
        (A K f) n (R K f) tape)

/-- The fixed-tape signed score is changed only by the physical source and
root captures. Both terms are paid even if their two clocks coincide. -/
theorem fixed_difference_for
    (sourceIdle : SourceIdle K f n normal component D) (rootIdle : RootIdle K f n component D) :
    (prob (fixedOrdinary K f n tape test false) - prob (fixedOrdinary K f n tape test true)) -
      (prob (fixedFrozen K f n component D choose tape test false) -
       prob (fixedFrozen K f n component D choose tape test true)) =
      2 * ((∑ j, fixedSourceLossFor K f n normal component D choose tape test j) +
        ∑ j, fixedRootLossFor K f n component D choose tape test j) := by
  have whole := fixed_clock_difference K f n D choose (mask K f n component) tape normal (endAt K f n) test
  dsimp only at whole
  rw [whole]
  let src := fun j => sourceAtClock K f n component D choose tape test false j -
    sourceAtClock K f n component D choose tape test true j
  let post := fun j => rootAtClock K f n component D choose tape test false j -
    rootAtClock K f n component D choose tape test true j
  have sources : (∑ j ∈ Finset.range (endAt K f n), src j) = ∑ j, src (srcTicks K f n normal component j) :=
    sparse_sum _ _ src (fun _ => V19SourceClock.boundary_lt_horizon K f n normal _ (R K f))
      (fun j h => by simp [src,show ∀ b, sourceAtClock K f n component D choose tape test b j = 0 from
          fun b => sourceLoss_zero D (A K f) n (R K f) choose (mask K f n component) tape (test b) (endAt K f n) j
            (sourceIdle j (source_off K f n normal component j h))])
  have roots : (∑ j ∈ Finset.range (endAt K f n), post j) = ∑ j, post (rootTicks K f n component j) :=
    sparse_sum _ _ post (fun _ => mask_inside K f n normal _)
      (fun j h => by simp [post,show ∀ b, rootAtClock K f n component D choose tape test b j = 0 from
          fun b => rootLoss_zero D (A K f) n (R K f) choose (mask K f n component) tape (test b) (endAt K f n) j
            (rootIdle j (root_off K f n component j h))])
  change (∑ j ∈ Finset.range (endAt K f n), src j) + (∑ j ∈ Finset.range (endAt K f n), post j) = _
  rw [sources,roots]
  simp only [fixedSourceLossFor,fixedRootLossFor,← Finset.sum_div]
  change (∑ j, src (srcTicks K f n normal component j)) + (∑ j, post (rootTicks K f n component j)) =
    2 * ((∑ j, src (srcTicks K f n normal component j))/2 + (∑ j, post (rootTicks K f n component j))/2)
  ring

section Fair

private abbrev tapes := PMF.uniformOfFintype (Tape (A K f) n)

/-- Average the source loss with the original receiver-tape probabilities. -/
def sourceGuessingLossFor (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  ∑ tape, (tapes K f n tape).toReal * fixedSourceLossFor K f n normal component D choose tape test j

/-- Average the root loss with the original receiver-tape probabilities. -/
def rootGuessingLossFor (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  ∑ tape, (tapes K f n tape).toReal * fixedRootLossFor K f n component D choose tape test j

/-- The original native law and the same law with frozen first-hit recording
differ by the unconditioned source and root guessing losses. -/
theorem fair_difference_for
    (sourceIdle : SourceIdle K f n normal component D) (rootIdle : RootIdle K f n component D) :
    let P := (R K f).protocol (A K f).copies.protocol
    let ordinary := fun b => (run C P n ((R K f).valid n)).bind (test b)
    let frozen := fun b => (tapes K f n).bind fun tape =>
      fixedFrozen K f n component D choose tape test b
    (prob (ordinary false) - prob (ordinary true)) - (prob (frozen false) - prob (frozen true)) =
      2 * ((∑ j, sourceGuessingLossFor K f n normal component D choose test j) +
        ∑ j, rootGuessingLossFor K f n component D choose test j) := by
  dsimp only
  have original (b : Bool) :
      (run C ((R K f).protocol (A K f).copies.protocol) n ((R K f).valid n)).bind (test b) =
      (tapes K f n).bind fun tape => fixedOrdinary K f n tape test b := by
    unfold run
    rw [V19SenderPreKey.run_mixture,PMF.bind_bind]
    rfl
  rw [original false,original true,mixed_difference]
  simp_rw [fixed_difference_for K f n normal component D choose _ test sourceIdle rootIdle]
  let u := fun tape j => (tapes K f n tape).toReal * fixedSourceLossFor K f n normal component D choose tape test j
  let v := fun tape j => (tapes K f n tape).toReal * fixedRootLossFor K f n component D choose tape test j
  have exchange (g : Tape (A K f) n → Fin ((A K f).repetitionsPred n+1) → ℝ) :
      (∑ tape, ∑ j, g tape j) = ∑ j, ∑ tape, g tape j := Finset.sum_comm
  have regroup : (∑ tape, (tapes K f n tape).toReal * (2 *
      ((∑ j, fixedSourceLossFor K f n normal component D choose tape test j) +
      ∑ j, fixedRootLossFor K f n component D choose tape test j))) =
      2 * ((∑ tape, ∑ j, u tape j) + (∑ tape, ∑ j, v tape j)) := by
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [u,v,← Finset.mul_sum]
    ring
  rw [regroup,exchange u,exchange v]
  rfl

variable (negate : Bool)

/-- The canonical component test uses the same native continuation on both
endpoints of the physical recording comparison. -/
theorem ordinary_frozen_for
    (sourceIdle : SourceIdle K f n normal component D) (rootIdle : RootIdle K f n component D) :
    let test := V19OriginalGap.terminal (C := C) (A K f) n (R K f) negate normal component
    let ordinary := V19OriginalGap.ordinaryTest (C := C) (A K f) n (R K f) negate normal component
    let frozen := V19MarkedDecomposition.frozenTest D
      (A K f) n (R K f) choose negate normal component
    prob (ordinary false) - prob (ordinary true) =
       (prob (frozen false) - prob (frozen true)) +
       2 * ((∑ j, sourceGuessingLossFor K f n normal component D choose test j) +
         ∑ j, rootGuessingLossFor K f n component D choose test j) := by
  dsimp only
  have eq := fair_difference_for K f n normal component D choose
    (V19OriginalGap.terminal (C := C) (A K f) n (R K f) negate normal component) sourceIdle rootIdle
  dsimp only at eq
  rw [V19OriginalGap.frozenTest_eq, V19OriginalGap.frozenTest_eq]
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

end Fair
end Recorder

variable {W : ℕ} [NeZero W] {U Y Ω E L : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype L]
  (sourceInitial : Fin ((A K f).copies.count n) → U)
  (source : Fin ((A K f).copies.count n) → Transcript → C.Control → ClassicalInteraction.Instrument Y C.memory)
  (sourceSave : Fin ((A K f).copies.count n) → Y → U)
  (root : Fin ((A K f).copies.count n) → Transcript → Message → C.Control → U → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n)))

/-- Use only copies in the selected XOR component and the concrete native
source boundary. -/
abbrev rec : Recording C := recording (W := W) (A K f) n (clock K f n normal) (mask K f n component)
  sourceInitial source sourceSave root decode

private abbrev D := rec K f n normal component sourceInitial source sourceSave root decode (W := W)

variable (choose : Predicate (D K f n normal component sourceInitial source sourceSave root decode (W := W)) (A K f) n)
  (tape : Tape (A K f) n)
  (test : Bool → Option (native (C := C) K f n) → PMF Bool)

section IdleProofs

set_option allowUnsafeReducibility true in
attribute [local irreducible] ProverInstruments.Action.run PMF.pure V19OrderedRecorder.recording

private theorem sourceIdle : SourceIdle K f n normal component
    (D K f n normal component sourceInitial source sourceSave root decode (W := W)) := by
  intro j off
  exact capture_idle (A K f) n (clock K f n normal) (mask K f n component)
    sourceInitial source sourceSave root decode j off

private theorem rootIdle : RootIdle K f n component
    (D K f n normal component sourceInitial source sourceSave root decode (W := W)) := by
  intro j off
  exact emit_no_post (A K f) n (clock K f n normal) (mask K f n component)
    sourceInitial source sourceSave root decode j off

end IdleProofs

def fixedSourceLoss (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  fixedSourceLossFor K f n normal component
    (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose tape test j

def fixedRootLoss (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  fixedRootLossFor K f n component
    (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose tape test j

def sourceGuessingLoss (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  sourceGuessingLossFor K f n normal component
    (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose test j

def rootGuessingLoss (j : Fin ((A K f).repetitionsPred n+1)) : ℝ :=
  rootGuessingLossFor K f n component
    (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose test j

abbrev fixed_difference := fixed_difference_for K f n normal component
  (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose tape test
  (sourceIdle K f n normal component sourceInitial source sourceSave root decode (W := W))
  (rootIdle K f n normal component sourceInitial source sourceSave root decode (W := W))

abbrev fair_difference := fair_difference_for K f n normal component
  (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose test
  (sourceIdle K f n normal component sourceInitial source sourceSave root decode (W := W))
  (rootIdle K f n normal component sourceInitial source sourceSave root decode (W := W))

abbrev ordinary_frozen (negate : Bool) := ordinary_frozen_for K f n normal component
  (D K f n normal component sourceInitial source sourceSave root decode (W := W)) choose negate
  (sourceIdle K f n normal component sourceInitial source sourceSave root decode (W := W))
  (rootIdle K f n normal component sourceInitial source sourceSave root decode (W := W))

end Component
end
end OwfCommit.V19OrderedTransfer
