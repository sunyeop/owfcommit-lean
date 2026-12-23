import V19MarkedDraw

/-! Telescoping comparisons insert private recording one clock at a time,
always completing the suffix with the original sender. -/
namespace OwfCommit.V19RecordingTransfer

open NativeSenderOpening PrefixExecution TwoPhaseCommitment ProverInstruments
open V19KeyInjection V19PrivateStopping
open scoped Classical ENNReal
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)

private abbrev P := R.protocol A.copies.protocol
private abbrev original := process C (P A R) n (R.valid n)
private abbrev Native := V19FirstHitContinuation.Native (C := C) A n R
private abbrev frozen (j : ℕ) (enabled : Active A n) := V19RecordedFirstHit.run D A n R choose tape j enabled
private abbrev position := V19RecordedFirstHit.senderPosition D A n R tape

variable (terminal : Option (Native (C := C) A n R) → PMF Bool) (horizon : ℕ)

private def tail (j : ℕ) (p : Option (Native (C := C) A n R)) : PMF Bool :=
  (V19FirstHitContinuation.suffix A n R j p (horizon-j)).bind terminal

/-- Record at the first `j` clocks, then resume the sender without recording. -/
def hybrid (j : ℕ) : PMF Bool :=
  (frozen D A n R choose tape j active).bind fun s =>
    tail A n R terminal horizon j (position D A n R tape s)

theorem suffix_first (j k : ℕ) (p : Option (Native (C := C) A n R)) :
    V19FirstHitContinuation.suffix A n R j p (k+1) =
      ((original (C := C) A n R).advance j p).bind fun q => V19FirstHitContinuation.suffix A n R (j+1) q k := by
  induction k with
  | zero => simp [V19FirstHitContinuation.suffix,PMF.pure_bind,PMF.bind_pure]
  | succ k ih =>
    rw [V19FirstHitContinuation.suffix,ih,PMF.bind_bind]
    congr 1
    funext q
    rw [V19FirstHitContinuation.suffix, show j+(k+1) = j+1+k by omega]

private theorem suffix_initial (k : ℕ) :
    V19FirstHitContinuation.suffix A n R 0 (some (start C (P A R) n tape)) k =
      (V19SenderPreKey.onTape C (P A R) n (R.valid n) tape).run k := by
  induction k with
  | zero => simp [V19FirstHitContinuation.suffix,Process.run,V19SenderPreKey.onTape,PMF.pure_map]
  | succ k ih => rw [V19FirstHitContinuation.suffix,ih,Process.run,Nat.zero_add]; rfl

theorem hybrid_initial : hybrid D A n R choose active tape terminal horizon 0 =
    ((V19SenderPreKey.onTape C (P A R) n (R.valid n) tape).run horizon).bind terminal := by
  unfold hybrid
  rw [show frozen D A n R choose tape 0 active = PMF.pure ⟨some (first D),none⟩ from rfl,PMF.pure_bind]
  change (V19FirstHitContinuation.suffix A n R 0 (some (start C (P A R) n tape)) (horizon-0)).bind terminal = _
  rw [Nat.sub_zero,suffix_initial]

theorem hybrid_final : hybrid D A n R choose active tape terminal horizon horizon =
    (frozen D A n R choose tape horizon active).bind (terminal ∘ position D A n R tape) := by
  simp only [hybrid,tail,Nat.sub_self,V19FirstHitContinuation.suffix,PMF.pure_bind,Function.comp_def]

private def ordinary (j : ℕ) (s : V19RecordedFirstHit.Snapshot D A n) : PMF Bool :=
  ((original (C := C) A n R).advance j (position D A n R tape s)).bind (tail A n R terminal horizon (j+1))

private def recorded (j : ℕ) (s : V19RecordedFirstHit.Snapshot D A n) : PMF Bool :=
  (V19RecordedFirstHit.advance D A n R choose tape j s active).bind fun next =>
    tail A n R terminal horizon (j+1) (position D A n R tape next)

private theorem tail_step {j : ℕ} (early : j < horizon) (s : V19RecordedFirstHit.Snapshot D A n) :
    tail A n R terminal horizon j (position D A n R tape s) = ordinary D A n R tape terminal horizon j s := by
  have remaining : horizon-j = (horizon-(j+1))+1 := by omega
  unfold tail ordinary
  rw [remaining,suffix_first,PMF.bind_bind]
  rfl

private theorem step_marked (j : ℕ) (p : Option (Row D)) (h : V19RecordedFirstHit.Hit D A n) :
    ordinary D A n R tape terminal horizon j ⟨p,some h⟩ =
      recorded D A n R choose active tape terminal horizon j ⟨p,some h⟩ := by
  unfold ordinary recorded
  rw [← V19RecordedFirstHit.marked_sender_step D A n R choose tape j p h active,PMF.bind_map]
  rfl

/-- Score an ordinary step on a still-recording prefix, then the native suffix.
Missing prefixes score false in both local experiments. -/
def pendingOrdinary (j : ℕ) : Option (Row D) → PMF Bool
  | none => PMF.pure false
  | some p => ordinary D A n R tape terminal horizon j ⟨some p,none⟩

def pendingRecorded (j : ℕ) : Option (Row D) → PMF Bool
  | none => PMF.pure false
  | some p => recorded D A n R choose active tape terminal horizon j ⟨some p,none⟩

private abbrev prob (law : PMF Bool) : ℝ := (law true).toReal

/-- The signed change at a clock is evaluated on the actual pending prefix
law. Prior hits and aborts receive zero change. -/
def pendingLoss (j : ℕ) : ℝ :=
  let μ := (pruned D A n R choose tape active).run j
  prob (μ.bind (pendingOrdinary D A n R tape terminal horizon j)) -
    prob (μ.bind (pendingRecorded D A n R choose active tape terminal horizon j))

private theorem difference_weighted {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (before after : X → PMF Bool) :
    prob (μ.bind before) - prob (μ.bind after) =
      ∑ j, ProverResponseLaw.prefixWeight μ e j * (prob (before (e j).val) - prob (after (e j).val)) := by
  unfold prob
  rw [ProverResponseLaw.Sectors.bind_support μ e,ProverResponseLaw.Sectors.bind_support μ e,
    ENNReal.toReal_sum,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,ProverResponseLaw.prefixWeight,mul_sub,Finset.sum_sub_distrib]
  · exact fun j _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((after _).apply_ne_top _)
  · exact fun j _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((before _).apply_ne_top _)

theorem pendingLoss_weighted (j : ℕ) {k : ℕ}
    (e : Fin k ≃ ((pruned D A n R choose tape active).run j).support) :
    pendingLoss D A n R choose active tape terminal horizon j =
      ∑ l, ProverResponseLaw.prefixWeight _ e l *
        (prob (pendingOrdinary D A n R tape terminal horizon j (e l).val) -
          prob (pendingRecorded D A n R choose active tape terminal horizon j (e l).val)) :=
  difference_weighted _ e _ _

private theorem pending_point (j : ℕ) (s : V19RecordedFirstHit.Snapshot D A n) :
    prob (ordinary D A n R tape terminal horizon j s) -
      prob (recorded D A n R choose active tape terminal horizon j s) =
    prob (pendingOrdinary D A n R tape terminal horizon j (V19RecordedFirstHit.pending D A n s)) -
      prob (pendingRecorded D A n R choose active tape terminal horizon j (V19RecordedFirstHit.pending D A n s)) := by
  rcases s with ⟨p,_ | h⟩
  · cases p with
    | none => simp [ordinary,recorded,V19RecordedFirstHit.advance,V19RecordedFirstHit.pending,
        position,V19RecordedFirstHit.senderPosition,Process.advance,PMF.pure_bind,pendingOrdinary,pendingRecorded]
    | some p => rfl
  · simp [step_marked D A n R choose active tape terminal horizon j p h,
      V19RecordedFirstHit.pending,pendingOrdinary,pendingRecorded]

/-- Two adjacent hybrids differ by exactly the pending score change. -/
theorem hybrid_step {j : ℕ} (early : j < horizon) :
    prob (hybrid D A n R choose active tape terminal horizon j) -
      prob (hybrid D A n R choose active tape terminal horizon (j+1)) =
        pendingLoss D A n R choose active tape terminal horizon j := by
  let μ := frozen D A n R choose tape j active
  let _ : Fintype μ.support := (V19MarkedDraw.frozen_finite D A n R choose active tape j).fintype
  let e : Fin (Fintype.card μ.support) ≃ μ.support := (Fintype.equivFin _).symm
  unfold hybrid pendingLoss
  simp_rw [tail_step D A n R tape terminal horizon early]
  have next : frozen D A n R choose tape (j+1) active =
      μ.bind (fun s => V19RecordedFirstHit.advance D A n R choose tape j s active) := rfl
  rw [next,PMF.bind_bind,← V19RecordedFirstHit.pending_law D A n R choose tape j active]
  simp only [PMF.bind_map]
  change prob (μ.bind (ordinary D A n R tape terminal horizon j)) -
    prob (μ.bind (recorded D A n R choose active tape terminal horizon j)) = _
  rw [difference_weighted μ e,difference_weighted μ e]
  exact Finset.sum_congr rfl fun l _ => congrArg (fun x => ProverResponseLaw.prefixWeight μ e l * x)
    (pending_point D A n R choose active tape terminal horizon j (e l).val)

private theorem telescope (a : ℕ → ℝ) (N : ℕ) :
    a 0 - a N = ∑ j ∈ Finset.range N, (a j - a (j+1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,← ih]; ring

/-- Exact change in terminal success from the original fixed-tape sender to
the same sender with first-hit recording. No sign assumption is needed. -/
theorem telescoping :
    prob (((V19SenderPreKey.onTape C (P A R) n (R.valid n) tape).run horizon).bind terminal) -
      prob ((frozen D A n R choose tape horizon active).bind (terminal ∘ position D A n R tape)) =
        ∑ j ∈ Finset.range horizon, pendingLoss D A n R choose active tape terminal horizon j := by
  rw [← hybrid_initial D A n R choose active tape terminal horizon,
      ← hybrid_final D A n R choose active tape terminal horizon]
  rw [telescope (fun j => prob (hybrid D A n R choose active tape terminal horizon j)) horizon]
  exact Finset.sum_congr rfl fun j hj => hybrid_step D A n R choose active tape terminal horizon (Finset.mem_range.mp hj)

/-- For two test orientations, telescope their signed gap with the same
pending prefix weights for both orientations. -/
theorem telescoping_gap (test : Bool → Option (Native (C := C) A n R) → PMF Bool) :
    let score := fun b => prob (((V19SenderPreKey.onTape C (P A R) n (R.valid n) tape).run horizon).bind (test b))
    let frozenScore := fun b => prob ((frozen D A n R choose tape horizon active).bind
      (test b ∘ position D A n R tape))
    (score false - score true) - (frozenScore false - frozenScore true) =
      ∑ j ∈ Finset.range horizon, (pendingLoss D A n R choose active tape (test false) horizon j -
        pendingLoss D A n R choose active tape (test true) horizon j) := by
  dsimp only
  rw [Finset.sum_sub_distrib,← telescoping D A n R choose active tape (test false) horizon,
    ← telescoping D A n R choose active tape (test true) horizon]
  ring

/-- Apply the ordinary public receiver and abort rule to a physical emitted
row, forgetting only the private record. -/
def unfilteredPosition (p : Row D) (out : Option (Emission D)) : Option (Native (C := C) A n R) :=
  out.bind fun e => (answer D n R p.transcript e (wire A n R tape p.transcript e.digest)).map
    fun q => ⟨tape,q.transcript,q.control,q.state⟩

/-- The extra failure test in the private search is reached only at an
active branch clock with a nonsingleton reply. -/
def malformedReply (j : ℕ) (p : Row D) (out : Option (Emission D)) : Bool :=
  (scheduled A n j).any active && out.any (fun e => (wire A n R tape p.transcript e.digest).length != 1)

/-- Erasing the mark leaves the same post-capture sender position. A generic
public rule may separately allow a malformed scheduled branch through. -/
theorem search_position (j : ℕ) (p : Row D) (out : Option (Emission D)) :
    position D A n R tape (V19RecordedFirstHit.search D A n R choose tape j p active out) =
      if malformedReply D A n R active tape j p out then none else unfilteredPosition D A n R tape p out := by
  cases out with
  | none => simp [V19RecordedFirstHit.search,V19RecordedFirstHit.senderPosition,unfilteredPosition,malformedReply]
  | some e =>
    have compare (r : Message) (accepted : Option (Row D)) :
        position D A n R tape (match accepted with
          | none => ⟨none,none⟩
          | some q => match scheduled A n j with
            | none => ⟨some q,none⟩
            | some i => if active i then
                match r with
                | [b] => if b = choose i p.transcript e.digest e.memory then ⟨some q,some ⟨i,p.transcript,e,b⟩⟩
                         else ⟨some q,none⟩
                | _ => ⟨none,none⟩
              else ⟨some q,none⟩) =
          (if (scheduled A n j).any active && r.length != 1 then none
            else accepted.map (fun q => ⟨tape,q.transcript,q.control,q.state⟩)) := by
      cases accepted with
      | none => simp [V19RecordedFirstHit.senderPosition]
      | some q =>
        cases scheduled A n j with
        | none => rfl
        | some i =>
          cases enabled : active i with
          | false => simp [enabled,V19RecordedFirstHit.senderPosition]
          | true =>
            cases r with
            | nil => simp [enabled,V19RecordedFirstHit.senderPosition]
            | cons b rest =>
              cases rest with
              | nil =>
                by_cases same : b = choose i p.transcript e.digest e.memory <;>
                  simp [enabled,same,V19RecordedFirstHit.senderPosition]
              | cons c rest => simp [enabled,V19RecordedFirstHit.senderPosition]
    exact compare _ _

/-- The unfiltered trial inserts only capture, including any capture failure,
before resuming the original sender. -/
def pendingCapture (j : ℕ) : Option (Row D) → PMF Bool
  | none => PMF.pure false
  | some p => (emit D j p).bind fun out =>
      tail A n R terminal horizon (j+1) (unfilteredPosition D A n R tape p out)

/-- A capture acting as the identity contributes zero physical loss. -/
theorem pendingCapture_eq_ordinary (j : ℕ) (p : Row D)
    (idle : (D.capture j p.transcript p.control p.memory).run p.state = PMF.pure (some ([],p.memory,p.state)))
    (after : emit D j p = emitBefore D j p) :
    pendingCapture D A n R tape terminal horizon j (some p) =
      pendingOrdinary D A n R tape terminal horizon j (some p) := by
  simp only [pendingCapture,after,emitBefore,idle,PMF.pure_bind,PMF.bind_map,pendingOrdinary,ordinary,
    position,V19RecordedFirstHit.senderPosition,Option.map_some,Process.advance,original,process]
  congr 1
  funext out
  rcases out with _ | ⟨m,c,s⟩
  · rfl
  · let t := p.transcript ++ [(m,wire A n R tape p.transcript m)]
    change tail A n R terminal horizon (j+1)
      ((if R.valid n t then some (⟨t,c,s,p.memory⟩ : Row D) else none).map
        (fun q => ⟨tape,q.transcript,q.control,q.state⟩)) =
      tail A n R terminal horizon (j+1) (if R.valid n t then some ⟨tape,t,c,s⟩ else none)
    split <;> rfl

/-- On a live pending row the recorded experiment uses the actual emitted
law and differs from capture only by the explicit malformed-reply filter. -/
theorem pendingRecorded_filtered (j : ℕ) (p : Row D) :
    pendingRecorded D A n R choose active tape terminal horizon j (some p) =
      (emit D j p).bind fun out => tail A n R terminal horizon (j+1)
        (if malformedReply D A n R active tape j p out then none else unfilteredPosition D A n R tape p out) := by
  change ((emit D j p).map (V19RecordedFirstHit.search D A n R choose tape j p active)).bind
    (fun next => tail A n R terminal horizon (j+1) (position D A n R tape next)) = _
  rw [PMF.bind_map]
  congr 1
  funext out
  exact congrArg (tail A n R terminal horizon (j+1)) (search_position D A n R choose active tape j p out)

/-- If all discarded outputs already failed the public rule, the full
recording step and the physical capture step have the same score. -/
theorem pendingRecorded_eq_capture (j : ℕ) (p : Row D)
    (noExtra : ∀ out ∈ (emit D j p).support, malformedReply D A n R active tape j p out = true →
      unfilteredPosition D A n R tape p out = none) :
    pendingRecorded D A n R choose active tape terminal horizon j (some p) =
      pendingCapture D A n R tape terminal horizon j (some p) := by
  rw [pendingRecorded_filtered D A n R choose active tape terminal horizon,pendingCapture,
    ← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  congr 1
  funext out supported
  by_cases bad : malformedReply D A n R active tape j p out = true
  · rw [ite_eq_left bad,noExtra out supported bad]
  · rw [ite_eq_right bad]

/-- Separate the signed effect of capture from the malformed-reply filter. -/
theorem pendingLoss_split (j : ℕ) :
    let μ := (pruned D A n R choose tape active).run j
    let before := prob (μ.bind (pendingOrdinary D A n R tape terminal horizon j))
    let captured := prob (μ.bind (pendingCapture D A n R tape terminal horizon j))
    let after := prob (μ.bind (pendingRecorded D A n R choose active tape terminal horizon j))
    pendingLoss D A n R choose active tape terminal horizon j = (before-captured) + (captured-after) := by
  unfold pendingLoss
  ring

end
end OwfCommit.V19RecordingTransfer
