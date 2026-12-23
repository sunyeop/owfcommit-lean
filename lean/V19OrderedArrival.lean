import V19MarkedDraw
import V19PendingPrefix

/-! Factor the first-hit interaction after the recorded mask has been sent
and before its key reply. The continuation uses exactly that emission. -/
namespace OwfCommit.V19OrderedArrival

open NativeSenderOpening PrefixExecution ProverInstruments TwoPhaseCommitment
open V19BranchExecution V19KeyInjection V19PrivateStopping V19FirstHitContinuation
open V19RecordedFirstHit (Hit advance atCopy search)
open V19RecordedRun (Slots)
open scoped Classical
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

/-- The public prefix and the actual recorded sender emission. -/
structure Saved where
  transcript : Transcript
  emission : Emission D

/-- Run the recording and sender actions once, without a receiver reply. -/
def emission (j : ℕ) : Option (Row D) → PMF (Option (Saved D))
  | none => PMF.pure none
  | some p => (emit D j p).map (Option.map fun e => ⟨p.transcript,e⟩)

/-- Reply to the saved packet using the real tape. -/
def complete (tape : Tape A n) : Option (Saved D) → Option (Row D)
  | none => none
  | some m => answer D n R m.transcript m.emission (wire A n R tape m.transcript m.emission.digest)

variable (choose : Predicate D A n) (active : Active A n) (tape : Tape A n)
variable (i : Fin (A.copies.count n))

private abbrev cut := V19PreKeyExecution.boundary A n i

/-- The saved packet carries the actual prefix clock of the mask exchange. -/
theorem emission_clock {saved : Saved D}
    (seen : some saved ∈ (((pruned D A n R choose tape active).run (cut A n i)).bind
      (emission D (cut A n i))).support) :
    saved.transcript.length = cut A n i := by
  obtain ⟨row,live,out⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases row with _ | p
  · simp [emission] at out
  · have clock := (V19PendingPrefix.supported D A n R choose active tape _ live).1
    obtain ⟨emitted,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp out
    rcases emitted with _ | e
    · cases read
    · have same := congrArg Saved.transcript (Option.some.inj read)
      exact same.symm ▸ clock

private theorem no_answer_at_mask : scheduled A n (cut A n i) = none := by
  cases here : scheduled A n (cut A n i) with
  | none => rfl
  | some k =>
    have equal := scheduled_some A n here
    change k.val*A.copies.span n + A.firstRounds n + 1 = i.val*A.copies.span n + A.firstRounds n at equal
    by_cases early : i.val ≤ k.val
    · have offset := Nat.mul_le_mul_right (A.copies.span n) early
      omega
    · have offset := Nat.mul_le_mul_right (A.copies.span n) (show k.val+1 ≤ i.val by omega)
      rw [Nat.succ_mul] at offset
      have space : 1 < A.copies.span n := by
        change 1 < A.firstRounds n+3+A.secondRounds n+1
        omega
      omega

theorem mask_exchange (p : Option (Row D)) :
    (pruned D A n R choose tape active).advance (cut A n i) p =
      (emission D (cut A n i) p).map (complete D A n R tape) := by
  cases p with
  | none => simp [Process.advance,emission,complete,PMF.pure_map]
  | some p =>
    simp only [Process.advance,pruned,emission,PMF.map_comp]
    congr 1
    funext out
    cases out with
    | none => rfl
    | some e =>
      cases accepted : answer D n R p.transcript e (wire A n R tape p.transcript e.digest) <;>
        simp [next,keep,gate,complete,no_answer_at_mask A n i,accepted,Function.comp_apply]

private def finish (seen : Selected D A n R) : PMF (Selected D A n R) :=
  match seen with
  | none => PMF.pure none
  | some (h,q) =>
    (suffix A n R (answerAt A n i+1) q
      ((R.protocol A.copies.protocol).rounds n-(answerAt A n i+1))).map fun terminal => some (h,terminal)

/-- Answer the already-sent mask, perform the actual digest exchange, and
then run the native suffix of any selected first hit. -/
def kernel (saved : Option (Saved D)) : PMF (Selected D A n R) :=
  (arrival D A n R choose tape i active (complete D A n R tape saved)).bind (finish D A n R i)

@[simp] theorem kernel_none : kernel D A n R choose active tape i none = PMF.pure none := by
  simp [kernel,complete,arrival,advance,project,atCopy,finish,PMF.pure_bind]

private theorem answer_fits (normal : A.normal n = true) :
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

/-- The fixed-tape first-hit law factors at the actual recorded emission. -/
theorem fixed_atCut (normal : A.normal n = true) :
    (V19RecordedFirstHit.run D A n R choose tape ((R.protocol A.copies.protocol).rounds n) active).map
        (project D A n R tape i) =
      ((pruned D A n R choose tape active).run (cut A n i)).bind fun p =>
        (emission D (cut A n i) p).bind (kernel D A n R choose active tape i) := by
  let later := (R.protocol A.copies.protocol).rounds n - (answerAt A n i+1)
  have fact := V19FirstHitContinuation.fixedTape D A n R choose tape i active later
  have count : answerAt A n i+1+later = (R.protocol A.copies.protocol).rounds n :=
    Nat.add_sub_of_le (answer_fits A n R i normal)
  rw [count] at fact
  rw [fact]
  have exchange : ((pruned D A n R choose tape active).run (answerAt A n i)) =
      ((pruned D A n R choose tape active).run (cut A n i)).bind fun p =>
        (emission D (cut A n i) p).map (complete D A n R tape) := by
    change ((pruned D A n R choose tape active).run (cut A n i+1)) = _
    rw [Process.run]
    exact congrArg (((pruned D A n R choose tape active).run (cut A n i)).bind)
      (funext (mask_exchange D A n R choose active tape i))
  rw [exchange]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rfl

variable {F : NativeTargetHash.Family} {W : ℕ}
variable (slots : D.Memory → Fin (A.copies.count n) → Slots F n W)

/-- The supplied list survives the digest emission. This condition concerns
only the selected copy and does not constrain subsequent sender actions. -/
def DigestSlots : Prop := ∀ (p : Row D) (e : Emission D),
  some e ∈ (emit D (answerAt A n i) p).support → slots e.memory i = slots p.memory i

private theorem arrival_emission (p : Row D) {h : Hit D A n}
    {q : Option (Native (C := C) A n R)}
    (seen : some (h,q) ∈ (arrival D A n R choose tape i active (some p)).support) :
    some h.emission ∈ (emit D (answerAt A n i) p).support := by
  simp only [arrival,advance,PMF.map_comp] at seen
  obtain ⟨out,emitted,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  have marked : (search D A n R choose tape (answerAt A n i) p active out).firstHit = some h := by
    change project D A n R tape i (search D A n R choose tape (answerAt A n i) p active out) = some (h,q) at read
    simp [project,atCopy] at read
    exact read.1.1
  rcases out with _ | e
  · cases marked
  · have same : h.emission = e := by
      simp only [search,scheduled_answer] at marked
      split at marked
      · contradiction
      · split at marked
        · split at marked
          · split at marked
            · exact congrArg Hit.emission (Option.some.inj marked).symm
            · contradiction
          · contradiction
        · contradiction
    simpa only [same] using emitted

/-- Every selected mark reads the same list present on the already-sent
mask, even if the sender aborts during the native suffix. -/
theorem kernel_slots (persist : DigestSlots D A n i slots) {saved : Saved D}
    {h : Hit D A n} {terminal : Option (Native (C := C) A n R)}
    (seen : some (h,terminal) ∈ (kernel D A n R choose active tape i (some saved)).support) :
    slots h.emission.memory i = slots saved.emission.memory i := by
  unfold kernel at seen
  obtain ⟨found,afterDigest,continued⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases found with _ | ⟨mark,p⟩
  · simp [finish] at continued
  · obtain ⟨q,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp continued
    have same : mark = h := congrArg Prod.fst (Option.some.inj read)
    subst mark
    cases exchange : complete D A n R tape (some saved) with
    | none => simp [exchange,arrival,advance,project,atCopy,PMF.pure_map] at afterDigest
    | some accepted =>
      rw [exchange] at afterDigest
      have mem : accepted.memory = saved.emission.memory := by
        simp only [complete,answer] at exchange
        split at exchange
        · exact congrArg Row.memory (Option.some.inj exchange).symm
        · contradiction
      rw [← mem]
      exact persist _ _ (arrival_emission D A n R choose active tape i accepted afterDigest)

theorem fixed_draw (normal : A.normal n = true) :
    V19MarkedDraw.fixed D A n R choose active slots i tape =
      ((pruned D A n R choose tape active).run (cut A n i)).bind fun p =>
        (emission D (cut A n i) p).bind fun saved =>
          (kernel D A n R choose active tape i saved).map (V19MarkedDraw.readSelected D A n R slots i tape) := by
  rw [V19MarkedDraw.fixed]
  change ((V19RecordedFirstHit.run D A n R choose tape ((R.protocol A.copies.protocol).rounds n) active).map
    (V19MarkedDraw.readSelected D A n R slots i tape ∘ project D A n R tape i)) = _
  rw [← PMF.map_comp,fixed_atCut D A n R choose active tape i normal]
  simp only [PMF.map_bind]

/-- The physical observations of the fair frozen run have the ordered
mask-cut factorization. -/
theorem fair_draw (normal : A.normal n = true) :
    V19MarkedDraw.fair D A n R choose active slots i =
      (PMF.uniformOfFintype (Tape A n)).bind fun tape =>
        ((pruned D A n R choose tape active).run (cut A n i)).bind fun p =>
          (emission D (cut A n i) p).bind fun saved =>
            (kernel D A n R choose active tape i saved).map (V19MarkedDraw.readSelected D A n R slots i tape) := by
  unfold V19MarkedDraw.fair
  exact congrArg ((PMF.uniformOfFintype (Tape A n)).bind) (funext fun tape =>
    fixed_draw D A n R choose active tape i slots normal)

/-- The identical cut is valid with the selected branch forced either way. -/
theorem forced_draw (normal : A.normal n = true) (branch : Bool) :
    V19MarkedDraw.forced D A n R choose active slots i branch =
      (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
        let tape := force A n i branch z
        ((pruned D A n R choose tape active).run (cut A n i)).bind fun p =>
          (emission D (cut A n i) p).bind fun saved =>
            (kernel D A n R choose active tape i saved).map (V19MarkedDraw.readSelected D A n R slots i tape) := by
  unfold V19MarkedDraw.forced
  exact congrArg ((PMF.uniformOfFintype (Coins A n i)).bind) (funext fun z =>
    fixed_draw D A n R choose active (force A n i branch z) i slots normal)

end
end OwfCommit.V19OrderedArrival
