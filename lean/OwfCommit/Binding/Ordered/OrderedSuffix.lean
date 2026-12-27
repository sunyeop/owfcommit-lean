import OwfCommit.Binding.Ordered.OrderedTarget
import OwfCommit.Recording.Coverage.PendingPrefix

/-! From the measured leaf boundary to the root mask, replay the intervening
sender and receiver exchanges on the returned state with the saved source data. -/
namespace OwfCommit.OrderedSuffix

open ClassicalInteraction NativeSenderOpening PrefixExecution ProverInstruments RecorderInstrument TwoPhaseCommitment
open BranchExecution PrivateStopping OrderedRecorder KeyInjection
open scoped Classical
noncomputable section

variable (A : Schedule) (n : ℕ) (clock : SourceClock A n) (i : Fin (A.copies.count n))
private abbrev mask := PreKeyExecution.boundary A n i

private theorem before_next {a b : Fin (A.copies.count n)} (lt : a.val < b.val) :
    answerAt A n a < b.val*A.copies.span n := by
  have next := Nat.mul_le_mul_right (A.copies.span n) lt
  rw [Nat.succ_mul] at next
  have room : A.firstRounds n+1 < A.copies.span n := by
    change A.firstRounds n+1 < A.firstRounds n+3+A.secondRounds n+1
    omega
  change a.val*A.copies.span n + A.firstRounds n+1 < _
  omega

private theorem no_source {j : ℕ} (after : clock.tick i < j) (early : j ≤ mask A n i) :
    sourceAt A n clock j = none := by
  cases tag : sourceAt A n clock j with
  | none => rfl
  | some k =>
    have eq := sourceAt_some A n clock tag
    rcases lt_trichotomy k.val i.val with lt | same | gt
    · have bound := (Nat.le_succ_of_le (clock.le_mask k)).trans_lt (before_next A n lt)
      have start := clock.start_le i
      omega
    · obtain rfl := Fin.ext same
      omega
    · have bound := (before_next A n gt).trans_le (clock.start_le k)
      change mask A n i + 1 < _ at bound
      omega

private theorem no_digest {j : ℕ} (late : clock.tick i ≤ j) (early : j ≤ mask A n i) :
    scheduled A n j = none := by
  cases tag : scheduled A n j with
  | none => rfl
  | some k =>
    have eq := scheduled_some A n tag
    by_cases lt : k.val < i.val
    · have bound := (before_next A n lt).trans_le (clock.start_le i)
      omega
    · have offset := Nat.mul_le_mul_right (A.copies.span n) (Nat.le_of_not_gt lt)
      change k.val * A.copies.span n + A.firstRounds n + 1 = j at eq
      change j ≤ i.val * A.copies.span n + A.firstRounds n at early
      omega

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (tape : Tape A n)

/-- The native exchange on the measured input, carrying the private source record. -/
def ordinary (j : ℕ) : Option (Row D) → PMF (Option (Row D))
  | none => PMF.pure none
  | some p => ((C.send j p.transcript p.control).run p.state).map fun
      | none => none
      | some (m,c,state) => answer D n R p.transcript ⟨m,c,state,p.memory⟩ (wire A n R tape p.transcript m)

def interval (offset : ℕ) (p : Option (Row D)) : ℕ → PMF (Option (Row D))
  | 0 => PMF.pure p
  | k+1 => (interval offset p k).bind (ordinary A n D R tape (offset+k))

variable {F : NativeTargetHash.Family} {W : ℕ} [NeZero W]
  {U Y Ω E L : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype L]
  (active : Active A n) (sourceInitial : Fin (A.copies.count n) → U)
  (source : Fin (A.copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (sourceSave : Fin (A.copies.count n) → Y → U)
  (root : Fin (A.copies.count n) → Transcript → Message → C.Control → U → Plan Ω E L C.memory)
  (decode : L → Option (Bits (F.width n)))

private abbrev recOp := recording (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode
variable (choose : Predicate (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n)


private theorem keep_native {j : ℕ} (off : scheduled A n j = none) (p : Row (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode))
    (out : Option (Emission (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode))) :
    keep (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) (next (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape j p out active) =
      out.bind (fun e => answer (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) n R p.transcript e (wire A n R tape p.transcript e.digest)) := by
  cases out with
  | none => rfl
  | some e =>
    simp only [next,gate,off,Option.bind_some]
    cases answer (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) n R p.transcript e (wire A n R tape p.transcript e.digest) <;> rfl

private theorem interior {j : ℕ} (after : clock.tick i < j) (early : j < mask A n i) (p : Option (Row (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode))) :
    (pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).advance j p = ordinary A n (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) R tape j p := by
  cases p with
  | none => rfl
  | some p =>
    change (emit (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) j p).map _ = _
    have pre := no_source A n clock i after early.le
    have post := no_digest A n clock i (j := j+1) (by omega) early
    rw [emit_idle A n clock active sourceInitial source sourceSave root decode j (by simp [pre]) (by simp [post])]
    simp only [PMF.map_comp, Function.comp_def,keep_native _ _ _ _ _ _ _ _ _ _ _ _ (no_digest A n clock i after.le early.le)]
    congr 1
    funext out
    cases out <;> rfl

/-- The physical source label and its conditional state enter the first native send together. -/
def measureSource : Option (Row (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode)) → PMF (Option (Row (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode)))
  | none => PMF.pure none
  | some p => (sourceMeasure A n clock active source sourceSave (clock.tick i) p.transcript p.control p.memory p.state).map
      fun out => some {p with memory := out.1, state := out.2}

private theorem first_exchange (strict : clock.tick i < mask A n i) (p : Option (Row (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode))) :
    (pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).advance (clock.tick i) p =
      (measureSource A n clock i active sourceInitial source sourceSave root decode p).bind
        (ordinary A n (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) R tape (clock.tick i)) := by
  cases p with
  | none => simp [Process.advance,measureSource,ordinary,PMF.pure_bind]
  | some p =>
    have post := no_digest A n clock i (j := clock.tick i + 1) (by omega) strict
    have tag := no_digest A n clock i (j := clock.tick i) (le_refl _) strict.le
    change (emit (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) (clock.tick i) p).map _ = _
    rw [emit_no_post A n clock active sourceInitial source sourceSave root decode _ (by simp [post]) p]
    unfold emitBefore
    rw [pre_law A n clock active source sourceSave]
    simp only [PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,measureSource]
    congr 1
    funext out
    simp only [ordinary,keep_native _ _ _ _ _ _ _ _ _ _ _ _ tag]
    congr 1
    funext result
    cases result <;> rfl

/-- At the actual mask boundary the intervening native interaction has consumed only
the source posterior and original receiver tape. An abort remains in the distribution. -/
theorem replay_to_mask (strict : clock.tick i < mask A n i) :
    (pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).run (mask A n i) =
      ((pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).run (clock.tick i)).bind fun p =>
        (measureSource A n clock i active sourceInitial source sourceSave root decode p).bind fun q =>
          interval A n (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) R tape (clock.tick i) q (mask A n i - clock.tick i) := by
  have aux (k : ℕ) (fits : clock.tick i + (k+1) ≤ mask A n i) :
      (pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).run (clock.tick i + (k+1)) = ((pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).run (clock.tick i)).bind fun p =>
        (measureSource A n clock i active sourceInitial source sourceSave root decode p).bind fun q =>
          interval A n (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) R tape (clock.tick i) q (k+1) := by
    induction k with
    | zero =>
      simp only [Process.run,interval,Nat.add_zero,PMF.pure_bind]
      congr 1
      funext p
      exact first_exchange A n clock i R tape active sourceInitial source sourceSave root decode choose strict p
    | succ k ih =>
      rw [show clock.tick i+(k+1+1) = (clock.tick i+(k+1))+1 by omega,Process.run,ih (by omega)]
      have step := funext (interior A n clock i R tape active sourceInitial source sourceSave root decode choose
        (by omega : clock.tick i < clock.tick i+(k+1)) (by omega : clock.tick i+(k+1) < mask A n i))
      rw [step]
      simp only [interval,PMF.bind_bind]
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show mask A n i - clock.tick i ≠ 0 by omega)
  have finish : clock.tick i+(k+1) = mask A n i := by omega
  simpa only [h,finish] using aux k finish.le

omit [NeZero W] in
/-- The native mask is sampled on the state returned by the intervening
exchanges. The earlier source instrument is run exactly once. -/
theorem sendMask_after_source (strict : clock.tick i < mask A n i)
    (t : Transcript) (s : SenderPreKey.Private C) (m : Memory F A n W U) :
    sourceSend A n clock active source sourceSave (mask A n i) t s m =
      PostMaskCut.sendMask (mask A n i) t s m := by
  simp only [sourceSend,sourceMeasure,no_source A n clock i strict (le_refl _),PMF.pure_bind]

/-- Joint distribution at the root cut of the original pruned run:
measure the source, execute every intervening exchange, send the mask,
and run the root instrument on its actual posterior. -/
theorem replay_root (strict : clock.tick i < mask A n i) (enabled : active i = true) :
    ((pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).run (mask A n i)).bind
        (OrderedArrival.emission (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) (mask A n i)) =
      ((pruned (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) A n R choose tape active).run (clock.tick i)).bind fun p =>
        (measureSource A n clock i active sourceInitial source sourceSave root decode p).bind fun q =>
          (interval A n (recOp (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode) R tape (clock.tick i) q (mask A n i - clock.tick i)).bind
            (OrderedTarget.maskEmission (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode i) := by
  rw [replay_to_mask A n clock i R tape active sourceInitial source sourceSave root decode choose strict,
    OrderedTarget.emission_at_mask (F := F) A n (W := W) clock active sourceInitial source sourceSave root decode i enabled]
  simp only [PMF.bind_bind]

end
end OwfCommit.OrderedSuffix
