import V19PrivateStopping

/-! Stop the private recorder at the first matching branch answer and
continue the same sender from the saved posterior. -/
namespace OwfCommit.V19RecordedFirstHit

open TwoPhaseCommitment NativeSenderOpening PrefixExecution ProverInstruments
open V19BranchExecution V19KeyInjection V19PrivateStopping
open scoped Classical ENNReal
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

/-- The pre-answer transcript, emitted digest, private record and sender
posterior from the first accepted matching branch reply. -/
structure Hit where
  copy : Fin (A.copies.count n)
  transcript : Transcript
  emission : Emission D
  branch : Bool

/-- Abort clears the current sender position, while an existing mark is
retained. The record is proof data and does not supply a second state to the sender. -/
structure Snapshot where
  row : Option (Row D)
  firstHit : Option (Hit D A n)

variable (choose : Predicate D A n) (tape : Tape A n)

def search (j : ℕ) (p : Row D) (active : Active A n) : Option (Emission D) → Snapshot D A n
  | none => ⟨none,none⟩
  | some e =>
    let r := wire A n R tape p.transcript e.digest
    match answer D n R p.transcript e r with
    | none => ⟨none,none⟩
    | some q => match scheduled A n j with
      | none => ⟨some q,none⟩
      | some i =>
        if active i then
          match r with
          | [b] =>
            if b = choose i p.transcript e.digest e.memory then ⟨some q,some ⟨i,p.transcript,e,b⟩⟩
            else ⟨some q,none⟩
          | _ => ⟨none,none⟩
        else ⟨some q,none⟩

def resume (j : ℕ) (p : Row D) (h : Hit D A n) : PMF (Snapshot D A n) :=
  ((C.send j p.transcript p.control).run p.state).map fun out =>
    ⟨out.bind fun (m,c,s) => answer D n R p.transcript ⟨m,c,s,h.emission.memory⟩
      (wire A n R tape p.transcript m), some h⟩

/-- The only call to the recorder is in the searching case. Once marked,
the actual sender runs directly with the same tape and current posterior. -/
def advance (j : ℕ) (s : Snapshot D A n) (active : Active A n := fun _ => true) : PMF (Snapshot D A n) :=
  match s.row, s.firstHit with
  | none, _ => PMF.pure s
  | some p, none => (emit D j p).map (search D A n R choose tape j p active)
  | some p, some h => resume D A n R tape j p h

def run (j : ℕ) (active : Active A n := fun _ => true) : PMF (Snapshot D A n) :=
  match j with
  | 0 => PMF.pure ⟨some (first D),none⟩
  | j+1 => (run j active).bind fun s => advance D A n R choose tape j s active

def pending (s : Snapshot D A n) : Option (Row D) :=
  if s.firstHit.isNone then s.row else none

/-- The sender's position, forgetting only the attached private record. -/
def senderPosition (s : Snapshot D A n) : Option (Position C (R.protocol A.copies.protocol) n) :=
  s.row.map fun p => ⟨tape,p.transcript,p.control,p.state⟩

/-- Each step after a hit has exactly the sender's original transition law.
The retained memory is not passed to the sender or the receiver. -/
theorem marked_sender_step (j : ℕ) (p : Option (Row D)) (h : Hit D A n)
    (active : Active A n := fun _ => true) :
    (advance D A n R choose tape j ⟨p,some h⟩ active).map (senderPosition D A n R tape) =
      (process C (R.protocol A.copies.protocol) n (R.valid n)).advance j
        (senderPosition D A n R tape ⟨p,some h⟩) := by
  cases p with
  | none => simp [advance,senderPosition,Process.advance,PMF.pure_map]
  | some p =>
    simp only [advance,resume,PMF.map_comp,senderPosition,Option.map_some,Process.advance,process]
    congr 1
    funext out
    rcases out with _ | ⟨m,c,s⟩
    · rfl
    · let t := p.transcript ++ [(m,wire A n R tape p.transcript m)]
      change senderPosition D A n R tape ⟨(if R.valid n t then some ⟨t,c,s,h.emission.memory⟩ else none),some h⟩ =
        (if R.valid n t then some ⟨tape,t,c,s⟩ else none)
      split <;> rfl

private theorem search_pending (j : ℕ) (p : Row D) (out : Option (Emission D)) (active : Active A n) :
    pending D A n (search D A n R choose tape j p active out) =
      keep D (next D A n R choose tape j p out active) := by
  cases out with
  | none => rfl
  | some e =>
    simp only [search,next]
    generalize wire A n R tape p.transcript e.digest = r
    cases ok : answer D n R p.transcript e r with
    | none => rfl
    | some q =>
      cases hj : scheduled A n j with
      | none => simp [gate,pending,keep,hj]
      | some i =>
        cases enabled : active i with
        | false => simp [gate,pending,keep,hj,enabled]
        | true =>
          cases r with
          | nil => simp [gate,pending,keep,hj,enabled]
          | cons b rest =>
            cases rest with
            | nil =>
              cases b <;> cases selected : choose i p.transcript e.digest e.memory <;>
                simp [gate,pending,keep,hj,selected,enabled]
            | cons c rest => simp [gate,pending,keep,hj,enabled]

private theorem pending_advance (j : ℕ) (s : Snapshot D A n) (active : Active A n) :
    (advance D A n R choose tape j s active).map (pending D A n) =
      (pruned D A n R choose tape active).advance j (pending D A n s) := by
  rcases s with ⟨_ | p,_ | h⟩
  · simp [advance,pending,Process.advance,PMF.pure_map]
  · simp [advance,pending,Process.advance,PMF.pure_map]
  · simp only [advance,pending,Option.isNone_none,ite_true,PMF.map_comp,Process.advance,pruned]
    apply congrArg (fun g => (emit D j p).map g)
    exact funext fun out => search_pending D A n R choose tape j p out active
  · simp only [advance,resume,PMF.map_comp]
    change (((C.send j p.transcript p.control).run p.state).map
      (Function.const _ none)) = PMF.pure none
    exact PMF.map_const _ _

/-- At every clock, the live prefixes still recording carry exactly the
unconditioned mass of the pruned physical execution. -/
theorem pending_law (j : ℕ) (active : Active A n := fun _ => true) :
    (run D A n R choose tape j active).map (pending D A n) = (pruned D A n R choose tape active).run j := by
  induction j with
  | zero => simp [run,Process.run,pruned,PMF.pure_map,pending]
  | succ j ih =>
    rw [run,PMF.map_bind,Process.run,← ih,PMF.bind_map]
    exact congrArg ((run D A n R choose tape j active).bind)
      (funext fun s => pending_advance D A n R choose tape j s active)

/-- Isolate the mark for one selected copy, even if the sender failed later. -/
def atCopy (i : Fin (A.copies.count n)) (s : Snapshot D A n) : Option (Hit D A n) :=
  s.firstHit.filter fun h => decide (h.copy = i)

theorem search_clock (j : ℕ) (p : Row D) (out : Option (Emission D)) (h : Hit D A n)
    (active : Active A n) (found : (search D A n R choose tape j p active out).firstHit = some h) :
    answerAt A n h.copy = j := by
  rcases out with _ | e
  · cases found
  · simp only [search] at found
    split at found
    · contradiction
    · split at found
      · contradiction
      · rename_i i hi
        split at found
        · split at found
          · split at found
            · obtain rfl := Option.some.inj found
              exact scheduled_some A n hi
            · contradiction
          · contradiction
        · contradiction

theorem earlier_hit (j : ℕ) (active : Active A n) {s : Snapshot D A n}
    (hs : s ∈ (run D A n R choose tape j active).support)
    {h : Hit D A n} (hh : s.firstHit = some h) : answerAt A n h.copy < j := by
  induction j generalizing s with
  | zero =>
    have eq := (PMF.mem_support_pure_iff _ _).mp hs
    subst s
    cases hh
  | succ j ih =>
    obtain ⟨prior, reached, step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    rcases prior with ⟨_ | p,_ | mark⟩
    · have eq := (PMF.mem_support_pure_iff _ _).mp step
      subst s
      cases hh
    · have eq := (PMF.mem_support_pure_iff _ _).mp step
      subst s
      exact (ih reached hh).trans_le (Nat.le_succ _)
    · obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp step
      exact (search_clock D A n R choose tape j p out h active hh).trans_lt (Nat.lt_succ_self _)
    · obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp step
      exact (ih reached hh).trans_le (Nat.le_succ _)

/-- The first-hit mark is generated by this exchange on a still-recording
prefix. A failed or previously hit prefix emits no new mark. -/
def arrival (i : Fin (A.copies.count n)) (p : Option (Row D)) (active : Active A n := fun _ => true) :
    PMF (Option (Hit D A n)) :=
  match p with
  | none => PMF.pure none
  | some p => (emit D (answerAt A n i) p).map
      (atCopy D A n i ∘ search D A n R choose tape (answerAt A n i) p active)

/-- An inactive branch answer cannot create a mark. -/
theorem arrival_inactive (i : Fin (A.copies.count n)) (p : Option (Row D)) (active : Active A n)
    (disabled : active i = false) : arrival D A n R choose tape i p active = PMF.pure none := by
  cases p with
  | none => rfl
  | some p =>
    have unmarked : atCopy D A n i ∘ search D A n R choose tape (answerAt A n i) p active =
        Function.const _ none := by
      funext out
      cases out with
      | none => rfl
      | some e =>
        simp only [Function.comp_apply,search,scheduled_answer,disabled,Bool.false_eq_true,ite_false]
        split <;> rfl
    rw [arrival,unmarked,PMF.map_const]

private theorem atCopy_step (i : Fin (A.copies.count n)) (j : ℕ) (s : Snapshot D A n)
    (active : Active A n) (different : answerAt A n i ≠ j) :
    (advance D A n R choose tape j s active).map (atCopy D A n i) = PMF.pure (atCopy D A n i s) := by
  rcases s with ⟨_ | p,_ | mark⟩
  · exact PMF.pure_map _ _
  · exact PMF.pure_map _ _
  · simp only [advance,PMF.map_comp]
    have constant : atCopy D A n i ∘ search D A n R choose tape j p active = Function.const _ none := by
      funext out
      simp only [Function.comp_apply,atCopy,Function.const_apply]
      cases found : (search D A n R choose tape j p active out).firstHit with
      | none => rfl
      | some h =>
        have distinct : h.copy ≠ i := fun eq =>
          different (eq ▸ search_clock D A n R choose tape j p out h active found)
        simp [Option.filter,distinct]
    rw [constant,PMF.map_const]
    rfl
  · simp only [advance,resume,PMF.map_comp]
    exact PMF.map_const _ _

/-- At and after the selected branch answer the mark has its arrival law.
The computation uses actual pruned prefix weights, and later aborts do
not erase a mark or create a second mark. -/
theorem copy_mark_law (i : Fin (A.copies.count n)) (later : ℕ) (active : Active A n := fun _ => true) :
    (run D A n R choose tape (answerAt A n i + 1 + later) active).map (atCopy D A n i) =
      ((pruned D A n R choose tape active).run (answerAt A n i)).bind
        (fun p => arrival D A n R choose tape i p active) := by
  induction later with
  | zero =>
    rw [Nat.add_zero,run,PMF.map_bind,← pending_law D A n R choose tape _ active,PMF.bind_map,
      ← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
    congr 1
    funext s hs
    have noMark : atCopy D A n i s = none := by
      unfold atCopy
      cases hm : s.firstHit with
      | none => rfl
      | some mark =>
        have early := earlier_hit D A n R choose tape _ active hs hm
        have distinct : mark.copy ≠ i := fun eq => (lt_irrefl (answerAt A n i)) (eq ▸ early)
        simp [Option.filter,distinct]
    rcases s with ⟨_ | p,_ | mark⟩
    · change (PMF.pure _).map (atCopy D A n i) = PMF.pure none
      rw [PMF.pure_map,noMark]
    · change (PMF.pure _).map (atCopy D A n i) = PMF.pure none
      rw [PMF.pure_map,noMark]
    · simp [advance,arrival,pending,PMF.map_comp]
    · change (resume D A n R tape (answerAt A n i) p mark).map (atCopy D A n i) = PMF.pure none
      rw [← noMark,resume,PMF.map_comp]
      exact PMF.map_const _ _
  | succ later ih =>
    rw [Nat.add_succ,run,PMF.map_bind]
    have different : answerAt A n i ≠ answerAt A n i + 1 + later := by omega
    simp_rw [atCopy_step D A n R choose tape i _ _ active different]
    exact ih

def fairRun (active : Active A n := fun _ => true) : PMF (Snapshot D A n) :=
  (PMF.uniformOfFintype (Tape A n)).bind fun r =>
    run D A n R choose r ((R.protocol A.copies.protocol).rounds n) active

private theorem normal_rounds (normal : A.normal n = true) :
    (R.protocol A.copies.protocol).rounds n = A.copies.count n*A.copies.span n := by
  change (if A.normal n then A.copies.count n*A.copies.span n else 1) = _
  simp [normal]

/-- Under the actual receiver tape, the unconditional mark distribution
for one copy is obtained at that copy's branch answer. -/
theorem fairRun_atCopy (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (active : Active A n := fun _ => true) :
    (fairRun D A n R choose active).map (atCopy D A n i) =
      (PMF.uniformOfFintype (Tape A n)).bind fun r =>
        ((pruned D A n R choose r active).run (answerAt A n i)).bind
          (fun p => arrival D A n R choose r i p active) := by
  have soon : answerAt A n i + 1 ≤ (R.protocol A.copies.protocol).rounds n := by
    rw [normal_rounds A n R normal]
    have slot : (i.val+1)*A.copies.span n ≤ A.copies.count n*A.copies.span n :=
      Nat.mul_le_mul_right _ i.isLt
    refine le_trans ?_ slot
    change i.val*A.copies.span n + A.firstRounds n + 1 + 1 ≤ _
    rw [Nat.succ_mul]
    have room : A.firstRounds n + 2 ≤ A.copies.span n := by
      change A.firstRounds n + 2 ≤ A.firstRounds n + 3 + A.secondRounds n + 1
      omega
    omega
  rw [fairRun, PMF.map_bind]
  congr 1
  funext r
  have atom := copy_mark_law D A n R choose r i
    ((R.protocol A.copies.protocol).rounds n - (answerAt A n i + 1)) active
  rw [Nat.add_sub_of_le soon] at atom
  exact atom

private theorem fairRun_pending (active : Active A n) :
    (fairRun D A n R choose active).map (pending D A n) =
      (PMF.uniformOfFintype (Tape A n)).bind fun r =>
        (pruned D A n R choose r active).run ((R.protocol A.copies.protocol).rounds n) := by
  rw [fairRun,PMF.map_bind]
  exact congrArg ((PMF.uniformOfFintype (Tape A n)).bind) (funext fun r => pending_law D A n R choose r _ active)

/-- Only the active branch answers contribute factors of one half. -/
theorem fairRun_noHit_active (active : Active A n) (normal : A.normal n = true) :
    ((fairRun D A n R choose active).map (Option.isSome ∘ pending D A n)) true ≤
      (1/2 : ℝ≥0∞)^((Finset.univ.filter fun i => active i = true).card) := by
  rw [← PMF.map_comp,fairRun_pending D A n R choose active]
  change noHitMass D A n R choose ((R.protocol A.copies.protocol).rounds n) active ≤ _
  rw [normal_rounds A n R normal]
  have all : activeSlots A n active (A.copies.count n) = Finset.univ.filter (fun i => active i = true) := by
    ext i
    simp [activeSlots]
  rw [← all]
  exact noHitMass_le_active D A n R active choose normal _ le_rfl

theorem fairRun_noHit (normal : A.normal n = true) :
    ((fairRun D A n R choose).map (Option.isSome ∘ pending D A n)) true ≤
      (1/2 : ℝ≥0∞)^(A.copies.count n) := by
  simpa using fairRun_noHit_active D A n R choose (fun _ => true) normal

end
end OwfCommit.V19RecordedFirstHit
