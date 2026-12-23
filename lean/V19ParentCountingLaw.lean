import V19ParentJobCoins

/-! Execute the real parent interval by visiting each triangular job in
order and drawing that job's rows only when they are sent. -/
namespace OwfCommit.V19ParentCountingLaw

open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader
open TwoPhaseCommitment V19KeyInjection V19PrivateStopping NativeSenderOpening ProverInstruments
open PrefixExecution
open scoped Classical

noncomputable section

section Steps

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

/-- Deliver one scheduled reply through the actual sender action and public
abort gate, with the existing private record present only in the row. -/
def step (j : ℕ) (word : Message) : Option (Row D) → PMF (Option (Row D))
  | none => PMF.pure none
  | some p => ((C.send j p.transcript p.control).run p.state).map fun
    | none => none
    | some (m,c,s) => answer D n R p.transcript ⟨m,c,s,p.memory⟩
        (if R.valid n p.transcript && R.senderOK n p.transcript m then word else [])

def drive : (j : ℕ) → List Message → Option (Row D) → PMF (Option (Row D))
  | _, [], p => PMF.pure p
  | j, q::qs, p => (step D R n j q p).bind (drive (j+1) qs)

theorem drive_append (j : ℕ) (left right : List Message) (p : Option (Row D)) :
    drive D R n j (left++right) p =
      (drive D R n j left p).bind (drive D R n (j+left.length) right) := by
  induction left generalizing j p with
  | nil => simp [drive]
  | cons q qs ih =>
    simp only [List.cons_append,drive,PMF.bind_bind]
    apply congrArg (PMF.bind (step D R n j q p))
    funext row
    rw [ih]
    simp only [List.length_cons]
    rw [show j+1+qs.length = j+(qs.length+1) by omega]

private theorem step_clock (j : ℕ) (word : Message) {p : Option (Row D)} {q : Row D}
    (seen : some q ∈ (step D R n j word p).support) :
    ∃ x, p = some x ∧ q.transcript.length = x.transcript.length+1 := by
  cases p with
  | none => simp [step] at seen
  | some p =>
    obtain ⟨z,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases z with _ | ⟨m,c,s⟩
    · cases read
    · let message := if R.valid n p.transcript && R.senderOK n p.transcript m then word else []
      let next := p.transcript ++ [(m,message)]
      change (if R.valid n next then some (⟨next,c,s,p.memory⟩ : Row D) else none) = some q at read
      by_cases valid : R.valid n next = true
      · rw [ite_eq_left valid] at read
        obtain rfl := Option.some.inj read
        exact ⟨p,rfl,by simp [next]⟩
      · rw [ite_eq_right valid] at read
        contradiction

/-- A pivot draws a uniform suffix, emits the actual encoded row and then
the blank acknowledgment. The next pivot observes the resulting posterior. -/
def freshRows : (remaining k pos j : ℕ) → Option (Row D) → PMF (Option (Row D))
  | 0, _, _, _, p => PMF.pure p
  | m+1, k, pos, j, p => (PMF.uniformOfFintype (Bits (k+m))).bind fun row =>
      (step D R n j (encodeRow pos row) p).bind fun q =>
        (step D R n (j+1) [] q).bind (freshRows m k (pos+1) (j+2))

theorem freshRows_eq (m k pos j : ℕ) (p : Option (Row D)) :
    (NativeIHSource.uniformRows k m).bind (fun rows => drive D R n j (rowReplies pos rows) p) =
      freshRows D R n m k pos j p := by
  induction m generalizing pos j p with
  | zero => simp [NativeIHSource.uniformRows,rowReplies,drive,freshRows]
  | succ m ih =>
    simp only [NativeIHSource.uniformRows,freshRows,PMF.bind_bind]
    apply congrArg (PMF.bind (PMF.uniformOfFintype (Bits (k+m))))
    funext row
    erw [PMF.bind_map (NativeIHSource.uniformRows k m) (fun tail => ((row,tail) : Rows (m+1) k))
      (fun rows : Rows (m+1) k => drive D R n j (rowReplies (m := m+1) (k := k) pos rows) p)]
    change ((NativeIHSource.uniformRows k m).bind fun tail =>
      (step D R n j (encodeRow pos row) p).bind fun q =>
        (step D R n (j+1) [] q).bind fun z => drive D R n (j+2) (rowReplies (pos+1) tail) z) = _
    rw [PMF.bind_comm (NativeIHSource.uniformRows k m) (step D R n j (encodeRow pos row) p)]
    apply congrArg (PMF.bind (step D R n j (encodeRow pos row) p))
    funext q
    rw [PMF.bind_comm (NativeIHSource.uniformRows k m) (step D R n (j+1) [] q)]
    apply congrArg (PMF.bind (step D R n (j+1) [] q))
    funext z
    exact ih (pos+1) (j+2) z

def freshJobs : (jobs : Jobs) → (j : ℕ) → Option (Row D) → PMF (Option (Row D))
  | [], _, p => PMF.pure p
  | (_,N)::jobs, j, p => (freshRows D R n N.challenges N.outputWidth 0 j p).bind
      (freshJobs jobs (j+N.rounds))

private theorem clock_cons (id : ℕ) (N : NodeSpec) (jobs : Jobs) : clock ((id,N)::jobs) = N.rounds+clock jobs := rfl

theorem freshJobs_append (left right : Jobs) (j : ℕ) (p : Option (Row D)) :
    freshJobs D R n (left++right) j p =
      (freshJobs D R n left j p).bind (freshJobs D R n right (j+clock left)) := by
  induction left generalizing j p with
  | nil => simp [freshJobs,clock]
  | cons job jobs ih =>
    rcases job with ⟨id,N⟩
    simp only [List.cons_append,freshJobs,clock_cons,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext row
    rw [ih,Nat.add_assoc]

/-- Fix any job decomposition. Its actual input law has executed only the
earlier jobs. Subsequent triangular draws do not affect this input row. -/
theorem at_job (left right : Jobs) (id : ℕ) (N : NodeSpec) (j : ℕ) (p : Option (Row D)) :
    freshJobs D R n (left ++ (id,N) :: right) j p =
      (freshJobs D R n left j p).bind fun input =>
        (freshRows D R n N.challenges N.outputWidth 0 (j+clock left) input).bind
          (freshJobs D R n right (j+clock left+N.rounds)) := by
  rw [freshJobs_append]
  rfl

theorem freshJobs_eq (jobs : Jobs) (j : ℕ) (p : Option (Row D)) :
    (V19ParentJobCoins.wordLaw jobs).bind (fun words => drive D R n j words p) = freshJobs D R n jobs j p := by
  induction jobs generalizing j p with
  | nil => simp [V19ParentJobCoins.wordLaw,drive,freshJobs]
  | cons job jobs ih =>
    rcases job with ⟨id,N⟩
    simp only [V19ParentJobCoins.wordLaw,freshJobs,PMF.bind_bind,PMF.bind_map]
    rw [← freshRows_eq]
    rw [PMF.bind_bind]
    apply congrArg (PMF.bind (NativeIHSource.uniformRows N.outputWidth N.challenges))
    funext rows
    change ((V19ParentJobCoins.wordLaw jobs).bind fun suffix => drive D R n j (rowReplies 0 rows ++ suffix) p) = _
    simp only [drive_append,V19ParentJobCoins.row_length,NodeSpec.rounds]
    rw [PMF.bind_comm (V19ParentJobCoins.wordLaw jobs) (drive D R n j (rowReplies 0 rows) p)]
    apply congrArg (PMF.bind _)
    funext q
    exact ih (j+N.rounds) q

end Steps

section Selected

open V19FreshParent (sourceCut maskCut)
open V19ParentJobCoins (words jobs)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
  (normal : (V19Grid.schedule K f).normal n = true)

private abbrev A := V19Grid.schedule K f
variable (i : Fin ((A K f).copies.count n))
private abbrev src := sourceCut K f n normal i
private abbrev cut := maskCut K f n i
private abbrev span := cut K f n i - src K f n normal i
private abbrev interval := V19OrderedSuffix.interval (A K f) n D R

private theorem interval_first (r : Tape (A K f) n) (j k : ℕ) (p : Option (Row D)) :
    interval K f D R n r j p (k+1) =
      (V19OrderedSuffix.ordinary (A K f) n D R r j p).bind (fun q => interval K f D R n r (j+1) q k) := by
  induction k generalizing j p with
  | zero => simp [V19OrderedSuffix.interval]
  | succ k ih =>
    change (interval K f D R n r j p (k+1)).bind (V19OrderedSuffix.ordinary (A K f) n D R r (j+(k+1))) =
      (V19OrderedSuffix.ordinary (A K f) n D R r j p).bind (fun q =>
        (interval K f D R n r (j+1) q k).bind (V19OrderedSuffix.ordinary (A K f) n D R r (j+1+k)))
    rw [ih,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext row
    rw [show j+(k+1) = j+1+k by omega]

private theorem one_word (leaf : V19FreshParent.LeafPast K f n normal i) (parent : V19FreshParent.Parents K f n normal i)
    (j : ℕ) (p : Option (Row D)) (atClock : ∀ x, p = some x → x.transcript.length = j)
    (after : src K f n normal i ≤ j) (before : j < cut K f n i) :
    V19OrderedSuffix.ordinary (A K f) n D R (V19FreshParent.tape K f n normal i leaf parent) j p =
      step D R n j ((words K f n normal i parent)[j-src K f n normal i]?.getD []) p := by
  cases p with
  | none => rfl
  | some p =>
    simp only [V19OrderedSuffix.ordinary,step]
    apply congrArg (PMF.map · ((C.send j p.transcript p.control).run p.state))
    funext out
    rcases out with _ | ⟨m,c,s⟩
    · rfl
    · dsimp only
      rw [V19ParentJobCoins.reply_word K f n normal i R leaf parent p.transcript m
        (by rwa [atClock p rfl]) (by rwa [atClock p rfl])]
      rw [atClock p rfl]

private theorem interval_words (leaf : V19FreshParent.LeafPast K f n normal i)
    (parent : V19FreshParent.Parents K f n normal i) (left : List Message) (j : ℕ) (p : Option (Row D))
    (after : src K f n normal i ≤ j) (before : j+left.length ≤ cut K f n i)
    (taken : ((words K f n normal i parent).drop (j-src K f n normal i)).take left.length = left)
    (clock : ∀ x, p = some x → x.transcript.length = j) :
    interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) j p left.length = drive D R n j left p := by
  induction left generalizing j p with
  | nil => rfl
  | cons head tail ih =>
    have early : j < cut K f n i := by simp only [List.length_cons] at before; omega
    obtain ⟨rest,eq,pref⟩ : ∃ rest, (words K f n normal i parent).drop (j-src K f n normal i) = head::rest ∧
        rest.take tail.length = tail := by
      cases eq : (words K f n normal i parent).drop (j-src K f n normal i) with
      | nil => simp [eq] at taken
      | cons first rest =>
        simp only [eq,List.length_cons,List.take_succ_cons,List.cons.injEq] at taken
        exact ⟨rest,congrArg (· :: rest) taken.1,taken.2⟩
    have current : (words K f n normal i parent)[j-src K f n normal i]?.getD [] = head := by
      rw [← Nat.add_zero (j-src K f n normal i), ← List.getElem?_drop, eq]
      rfl
    simp only [List.length_cons,drive,interval_first,one_word K f D R n normal i leaf parent j p clock after early,current]
    let μ := step D R n j head p
    apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
    refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
    apply congrArg (PMF.bindOnSupport μ)
    funext row seen
    apply ih (j+1) row (by omega) (by simp only [List.length_cons] at before; omega)
    · rw [show j+1-src K f n normal i = (j-src K f n normal i)+1 by omega,← List.drop_drop,eq]
      exact pref
    · intro q eq
      rw [eq] at seen
      obtain ⟨x,back,len⟩ := step_clock D R n j head seen
      rw [len,clock x back]

private theorem parent_length (parent : V19FreshParent.Parents K f n normal i) :
    (words K f n normal i parent).length = span K f n normal i := by
  have cutSplit := V19SourceClock.preKey_split K f n normal i
  change cut K f n i = src K f n normal i + V19SourceClock.parentRounds K f n normal i at cutSplit
  rw [V19ParentJobCoins.words_length]
  unfold span
  omega

/-- A native partial interval can only read the corresponding prefix of
its parent reply words. It keeps the full classical record and state. -/
theorem interval_prefix (leaf : V19FreshParent.LeafPast K f n normal i) (parent : V19FreshParent.Parents K f n normal i)
    (p : Option (Row D)) (clock : ∀ x, p = some x → x.transcript.length = src K f n normal i)
    (k : ℕ) (early : k ≤ span K f n normal i) :
    interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) (src K f n normal i) p k =
      drive D R n (src K f n normal i) ((words K f n normal i parent).take k) p := by
  let pre := (words K f n normal i parent).take k
  have size : pre.length = k := by
    rw [List.length_take,Nat.min_eq_left (early.trans_eq (parent_length K f n normal i parent).symm)]
  change interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) (src K f n normal i) p k =
    drive D R n (src K f n normal i) pre p
  rw [← size]
  apply interval_words K f D R n normal i leaf parent pre _ p le_rfl
  · rw [size]
    have fit := V19SourceClock.boundary_le_preKey K f n normal i
    change src K f n normal i ≤ cut K f n i at fit
    unfold span at early
    omega
  · simp only [Nat.sub_self,List.drop_zero,size]
    rfl
  · exact clock

theorem interval_prefix_same (leaf : V19FreshParent.LeafPast K f n normal i)
    (parent other : V19FreshParent.Parents K f n normal i) (p : Option (Row D))
    (clock : ∀ x, p = some x → x.transcript.length = src K f n normal i)
    (k : ℕ) (early : k ≤ span K f n normal i)
    (same : (words K f n normal i parent).take k = (words K f n normal i other).take k) :
    interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) (src K f n normal i) p k =
      interval K f D R n (V19FreshParent.tape K f n normal i leaf other) (src K f n normal i) p k := by
  rw [interval_prefix K f D R n normal i leaf parent p clock k early,
    interval_prefix K f D R n normal i leaf other p clock k early,same]

theorem interval_fixed (leaf : V19FreshParent.LeafPast K f n normal i) (parent : V19FreshParent.Parents K f n normal i)
    (p : Option (Row D)) (clock : ∀ x, p = some x → x.transcript.length = src K f n normal i) :
    interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) (src K f n normal i) p (span K f n normal i) =
      drive D R n (src K f n normal i) (words K f n normal i parent) p := by
  rw [interval_prefix K f D R n normal i leaf parent p clock _ le_rfl]
  rw [← parent_length K f n normal i parent]
  simp

/-- The actual interval, averaged over the independent parent block, is
exactly the adaptive triangular job execution on the same saved row. -/
theorem native_jobs_eq (leaf : V19FreshParent.LeafPast K f n normal i) (p : Option (Row D))
    (clock : ∀ x, p = some x → x.transcript.length = src K f n normal i) :
    ((PMF.uniformOfFintype (V19FreshParent.Parents K f n normal i)).bind fun parent =>
      interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) (src K f n normal i) p (span K f n normal i)) =
    freshJobs D R n (jobs K f n normal i) (src K f n normal i) p := by
  simp only [interval_fixed K f D R n normal i leaf _ p clock]
  rw [← freshJobs_eq,← V19ParentJobCoins.words_law K f n normal i,PMF.bind_map]
  rfl

theorem native_job_prefix (prior later : Jobs) (partition : jobs K f n normal i = prior++later)
    (leaf : V19FreshParent.LeafPast K f n normal i) (p : Option (Row D))
    (atSource : ∀ x, p = some x → x.transcript.length = src K f n normal i) :
    ((PMF.uniformOfFintype (V19FreshParent.Parents K f n normal i)).bind fun parent =>
      interval K f D R n (V19FreshParent.tape K f n normal i leaf parent) (src K f n normal i) p (clock prior)) =
    freshJobs D R n prior (src K f n normal i) p := by
  have early : clock prior ≤ span K f n normal i := by
    let blank := V19FreshParent.blankParents K f n normal i
    rw [← parent_length K f n normal i blank,V19ParentJobCoins.words_length]
    change clock prior ≤ clock (jobs K f n normal i)
    rw [partition]
    simp [clock]
  have earlierWords : (PMF.uniformOfFintype (V19FreshParent.Parents K f n normal i)).map
      (List.take (clock prior) ∘ words K f n normal i) = V19ParentJobCoins.wordLaw prior := by
    rw [← PMF.map_comp,V19ParentJobCoins.words_law,partition,V19ParentJobCoins.wordLaw_take]
  simp only [interval_prefix K f D R n normal i leaf _ p atSource _ early]
  rw [← freshJobs_eq,← earlierWords,PMF.bind_map]
  rfl

end Selected

section Guarded

open V19PublicKey RecorderInstrument
open V19FreshParent (sourceRows sourceCut blankParents blankLeaves LeafPast Parents)
open V19ParentJobCoins (jobs)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I.wire f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev SourceContext (T padded estimates seeds indices fingerprints sites : ℕ) :=
  V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites

variable (ops : Fin ((A I.wire f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((A I.wire f).copies.count n) → SourceContext T padded estimates seeds indices fingerprints sites)
  (root : Fin ((A I.wire f).copies.count n) → Transcript → Message → C.Control →
    SourceContext T padded estimates seeds indices fingerprints sites → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((A I.wire f).componentsPred n+1))
  (i : Fin ((A I.wire f).copies.count n))

private abbrev guarded : Recording C :=
  V19GuardedTransfer.recorder I f C n normal ops initial root some (W := W) component

local notation "D₀" => (guarded I f C n normal ops initial root component (W := W))
local notation "R₀" => (V19Abort.rule I.wire f)
local notation "active₀" => (componentActive (A I.wire f) n component)

private abbrev choose : Predicate (guarded I f C n normal ops initial root component (W := W)) (A I.wire f) n :=
  fun copy t m mem => V19ScheduledRecorder.choose I f n copy t m mem.lists

local notation "choose₀" => (choose I f C n normal ops initial root component (W := W))

/-- The native guarded experiment is the adaptive job law, followed by the
real mask emission on that same state. No counting premise is used. -/
theorem guarded_job_law :
    V19RootCoverage.preRootLaw I f C n normal ops initial root component i (W := W) =
      (PMF.uniformOfFintype (LeafPast I.wire f n normal i)).bind fun leaf =>
        (sourceRows I.wire f D₀ R₀ n normal i choose₀ active₀
          (V19FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i))).bind fun row =>
          (freshJobs D₀ R₀ n (jobs I.wire f n normal i) (sourceCut I.wire f n normal i) row).bind
            (V19RootCoverage.sendAtMask I f C n normal ops initial root component i (W := W)) := by
  rw [V19FreshParent.guarded_preRootLaw I f C n normal ops initial root component i (W := W)]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (LeafPast I.wire f n normal i)))
  funext leaf
  let r := V19FreshParent.tape I.wire f n normal i leaf (blankParents I.wire f n normal i)
  let μ := sourceRows I.wire f D₀ R₀ n normal i choose₀ active₀ r
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext row live
  rw [← PMF.bind_bind]
  rw [native_jobs_eq I.wire f D₀ R₀ n normal i (blankLeaves I.wire f n normal i) row]
  intro x eq
  rw [eq] at live
  exact V19FreshParent.sourceRows_clock I.wire f D₀ R₀ n normal i choose₀ active₀ r live

end Guarded

end
end OwfCommit.V19ParentCountingLaw
