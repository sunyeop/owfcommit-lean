import OwfCommit.Recording.Coverage.RecordedFirstHit

/-! Factor the genuine frozen run at its selected branch answer. The first
mark and the terminal sender position are kept jointly, including abort. -/
namespace OwfCommit.FirstHitContinuation

open NativeSenderOpening PrefixExecution TwoPhaseCommitment BranchExecution
open KeyInjection PrivateStopping RecordedFirstHit
open scoped Classical

noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
variable (choose : Predicate D A n) (tape : Tape A n)

abbrev Native := Position C (R.protocol A.copies.protocol) n

abbrev Selected := Option (Hit D A n × Option (Native (C := C) A n R))

/-- Keep the mark even if this sender aborts after its selected branch reply. -/
def project (i : Fin (A.copies.count n)) (s : Snapshot D A n) : Selected D A n R :=
  (atCopy D A n i s).map fun h => (h,senderPosition D A n R tape s)

private def tag (i : Fin (A.copies.count n)) (h : Hit D A n) (p : Option (Native (C := C) A n R)) :
    Selected D A n R :=
  if h.copy = i then some (h,p) else none

private theorem project_mark (i : Fin (A.copies.count n)) (p : Option (Row D)) (h : Hit D A n) :
    project D A n R tape i ⟨p,some h⟩ = tag D A n R i h (senderPosition D A n R tape ⟨p,some h⟩) := by
  by_cases same : h.copy = i <;> simp [project,atCopy,tag,Option.filter,same]

private def dataStep (j : ℕ) : Selected D A n R → PMF (Selected D A n R)
  | none => PMF.pure none
  | some (h,p) => ((process C (R.protocol A.copies.protocol) n (R.valid n)).advance j p).map
      fun q => some (h,q)

/-- Iterate only the native sender's physical transition, with the original
tape already in the sender position at the selected answer. -/
def suffix (offset : ℕ) (p : Option (Native (C := C) A n R)) : ℕ → PMF (Option (Native (C := C) A n R))
  | 0 => PMF.pure p
  | later+1 => (suffix offset p later).bind
      ((process C (R.protocol A.copies.protocol) n (R.valid n)).advance (offset+later))

/-- Run the real arrival exchange on a still-recording prefix and retain its
accepted row together with its new mark. -/
def arrival (i : Fin (A.copies.count n)) (active : Fin (A.copies.count n) → Bool)
    (p : Option (Row D)) : PMF (Selected D A n R) :=
  (advance D A n R choose tape (answerAt A n i) ⟨p,none⟩ active).map (project D A n R tape i)

/-- Every marked arrival comes from an active copy and an accepted physical
branch reply. Its starting state is the sender posterior of that reply. -/
theorem arrival_supported (i : Fin (A.copies.count n)) (active : Fin (A.copies.count n) → Bool)
    {p : Option (Row D)} {h : Hit D A n} {q : Option (Native (C := C) A n R)}
    (seen : some (h,q) ∈ (arrival D A n R choose tape i active p).support) :
    active i = true ∧ ∃ prior accepted : Row D,
      p = some prior ∧ h.copy = i ∧ h.transcript = prior.transcript ∧
      wire A n R tape prior.transcript h.emission.digest = [h.branch] ∧
      answer D n R prior.transcript h.emission [h.branch] = some accepted ∧
      q = some ⟨tape,accepted.transcript,accepted.control,accepted.state⟩ := by
  cases p with
  | none => simp [arrival,advance,project,atCopy,PMF.pure_map] at seen
  | some prior =>
    simp only [arrival,advance,PMF.map_comp] at seen
    obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    change project D A n R tape i (search D A n R choose tape (answerAt A n i) prior active out) = some (h,q) at read
    cases out with
    | none => simp [search,project,atCopy] at read
    | some e =>
      cases success : answer D n R prior.transcript e (wire A n R tape prior.transcript e.digest) with
      | none => simp [search,success,project,atCopy] at read
      | some accepted =>
        simp only [search,success,scheduled_answer] at read
        by_cases live : active i = true
        · cases packet : wire A n R tape prior.transcript e.digest with
          | nil => simp [live,packet,project,atCopy] at read
          | cons b rest =>
            cases rest with
            | nil =>
              by_cases matched : b = choose i prior.transcript e.digest e.memory
              · have read' : (⟨i,prior.transcript,e,b⟩ : Hit D A n) = h ∧
                    some (⟨tape,accepted.transcript,accepted.control,accepted.state⟩ : Native (C := C) A n R) = q := by
                  simpa [live,packet,matched,project,atCopy,Option.filter,senderPosition] using read
                obtain ⟨rfl,rfl⟩ := read'
                exact ⟨live,prior,accepted,rfl,rfl,rfl,packet,by simpa only [packet] using success,rfl⟩
              · simp [live,packet,matched,project,atCopy] at read
            | cons c rest => simp [live,packet,project,atCopy] at read
        · simp [live,project,atCopy] at read

private def continueRead (offset later : ℕ) : Selected D A n R → PMF (Selected D A n R)
  | none => PMF.pure none
  | some (h,p) => (suffix A n R offset p later).map fun q => some (h,q)

private theorem continue_zero (offset : ℕ) (o : Selected D A n R) :
    continueRead D A n R offset 0 o = PMF.pure o := by
  rcases o with _ | ⟨h,p⟩
  · rfl
  · simp [continueRead,suffix,PMF.pure_map]

private theorem continue_succ (offset later : ℕ) (o : Selected D A n R) :
    (continueRead D A n R offset later o).bind (dataStep D A n R (offset+later)) =
      continueRead D A n R offset (later+1) o := by
  rcases o with _ | ⟨h,p⟩
  · exact PMF.pure_bind _ _
  · simp [continueRead,suffix,dataStep,PMF.bind_map,PMF.map_bind,Function.comp_def]

private theorem project_marked_step (i : Fin (A.copies.count n)) (j : ℕ)
    (p : Option (Row D)) (h : Hit D A n) (active : Fin (A.copies.count n) → Bool) :
    (advance D A n R choose tape j ⟨p,some h⟩ active).map (project D A n R tape i) =
      ((process C (R.protocol A.copies.protocol) n (R.valid n)).advance j
        (senderPosition D A n R tape ⟨p,some h⟩)).map (tag D A n R i h) := by
  rw [← marked_sender_step D A n R choose tape j p h active, PMF.map_comp]
  cases p with
  | none => simp only [advance,PMF.pure_map,Function.comp_apply,project_mark]
  | some p =>
    simp only [advance,resume,PMF.map_comp]
    refine congrArg (fun report => ((C.send j p.transcript p.control).run p.state).map report) ?_
    funext out
    exact project_mark D A n R tape i _ h

private theorem project_advance (i : Fin (A.copies.count n)) (j : ℕ) (s : Snapshot D A n)
    (active : Fin (A.copies.count n) → Bool) (different : answerAt A n i ≠ j) :
    (advance D A n R choose tape j s active).map (project D A n R tape i) =
      dataStep D A n R j (project D A n R tape i s) := by
  rcases s with ⟨p,_ | h⟩
  · cases p with
    | none => exact PMF.pure_map _ _
    | some p =>
      simp only [advance,PMF.map_comp]
      have never : project D A n R tape i ∘ search D A n R choose tape j p active = Function.const _ none := by
        funext out
        simp only [project,Function.comp_apply,Function.const_apply,atCopy]
        cases seen : (search D A n R choose tape j p active out).firstHit with
        | none => rfl
        | some mark =>
          have distinct : mark.copy ≠ i := fun eq =>
            different (eq ▸ search_clock D A n R choose tape j p out mark active seen)
          simp [Option.filter,distinct]
      rw [never, PMF.map_const]
      rfl
  · rw [project_marked_step D A n R choose tape i j p h active, project_mark]
    by_cases same : h.copy = i
    · have tag_eq : tag D A n R i h = fun q => some (h,q) := funext fun _ => ite_eq_left same
      rw [tag_eq]
      rfl
    · have tag_eq : tag D A n R i h = Function.const _ none := funext fun _ => ite_eq_right same
      rw [tag_eq,PMF.map_const]
      rfl

private theorem at_cut (i : Fin (A.copies.count n)) (active : Fin (A.copies.count n) → Bool) :
    (run D A n R choose tape (answerAt A n i+1) active).map (project D A n R tape i) =
      ((pruned D A n R choose tape active).run (answerAt A n i)).bind (arrival D A n R choose tape i active) := by
  rw [RecordedFirstHit.run,PMF.map_bind,← pending_law D A n R choose tape _ active,PMF.bind_map,
    ← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  congr 1
  funext s hs
  rcases s with ⟨p,_ | h⟩
  · rfl
  · have early := earlier_hit D A n R choose tape _ active hs (h := h) rfl
    have distinct : h.copy ≠ i := fun eq => (lt_irrefl (answerAt A n i)) (eq ▸ early)
    rw [project_marked_step D A n R choose tape i _ p h active]
    have tag_eq : tag D A n R i h = Function.const _ none := funext fun _ => ite_eq_right distinct
    rw [tag_eq,PMF.map_const]
    simp [Function.comp_apply,pending,arrival,advance,project,atCopy,PMF.pure_map]

/-- With the tape fixed, factor a selected first mark and the subsequent
sender state through its actual pruned prefix and accepted arrival. -/
theorem fixedTape (i : Fin (A.copies.count n)) (active : Fin (A.copies.count n) → Bool) (later : ℕ) :
    (run D A n R choose tape (answerAt A n i+1+later) active).map (project D A n R tape i) =
      ((pruned D A n R choose tape active).run (answerAt A n i)).bind fun p =>
        (arrival D A n R choose tape i active p).bind (continueRead D A n R (answerAt A n i+1) later) := by
  induction later with
  | zero =>
    have zero : continueRead D A n R (answerAt A n i+1) 0 = PMF.pure := funext (continue_zero D A n R _)
    simpa only [Nat.add_zero,zero,PMF.bind_pure] using at_cut D A n R choose tape i active
  | succ later ih =>
    rw [Nat.add_succ,RecordedFirstHit.run,PMF.map_bind]
    have different : answerAt A n i ≠ answerAt A n i+1+later := by omega
    simp_rw [project_advance D A n R choose tape i _ _ active different]
    change ((run D A n R choose tape (answerAt A n i+1+later) active).bind
      (dataStep D A n R (answerAt A n i+1+later) ∘ project D A n R tape i)) = _
    rw [← PMF.bind_map, ih]
    simp only [PMF.bind_bind,continue_succ]

private theorem answer_fits (normal : A.normal n = true) (i : Fin (A.copies.count n)) :
    answerAt A n i+1 ≤ (R.protocol A.copies.protocol).rounds n := by
  have rounds : (R.protocol A.copies.protocol).rounds n = A.copies.count n*A.copies.span n := by
    change (if A.normal n then A.copies.count n*A.copies.span n else 1) = _
    simp [normal]
  rw [rounds]
  have slot : (i.val+1)*A.copies.span n ≤ A.copies.count n*A.copies.span n := Nat.mul_le_mul_right _ i.isLt
  refine le_trans ?_ slot
  change i.val*A.copies.span n + A.firstRounds n + 1 + 1 ≤ _
  rw [Nat.succ_mul]
  have room : A.firstRounds n+2 ≤ A.copies.span n := by
    change A.firstRounds n+2 ≤ A.firstRounds n+3+A.secondRounds n+1
    omega
  omega

/-- The unconditioned joint law of a selected first-hit mark and the final
native sender state. Keep the sampled tape so the verifier can read the
same key and branch even if the continuation aborts. -/
theorem fairRun_atCopy (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (active : Fin (A.copies.count n) → Bool) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun r =>
      (run D A n R choose r ((R.protocol A.copies.protocol).rounds n) active).map
        (fun s => (r,project D A n R r i s))) =
      (PMF.uniformOfFintype (Tape A n)).bind fun r =>
        ((pruned D A n R choose r active).run (answerAt A n i)).bind fun p =>
          (arrival D A n R choose r i active p).bind fun seen =>
            match seen with
            | none => PMF.pure (r,none)
            | some (h,q) =>
              (suffix A n R (answerAt A n i+1) q
                ((R.protocol A.copies.protocol).rounds n-(answerAt A n i+1))).map
                fun terminal => (r,some (h,terminal)) := by
  congr 1
  funext r
  let later := (R.protocol A.copies.protocol).rounds n-(answerAt A n i+1)
  have fact := fixedTape D A n R choose r i active later
  have whole : answerAt A n i+1+later = (R.protocol A.copies.protocol).rounds n :=
    Nat.add_sub_of_le (answer_fits A n R normal i)
  rw [whole] at fact
  rw [show (fun s => (r,project D A n R r i s)) = (r,·) ∘ project D A n R r i from rfl,
    ← PMF.map_comp, fact,PMF.map_bind]
  congr 1
  funext p
  rw [PMF.map_bind]
  congr 1
  funext seen
  rcases seen with _ | ⟨mark,q⟩
  · exact PMF.pure_map _ _
  · simp [continueRead,PMF.map_comp,Function.comp_def,later]

end
end OwfCommit.FirstHitContinuation
