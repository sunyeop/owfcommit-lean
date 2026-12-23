import V19LookaheadWitness
import V19PublicRecordingBound
import V19TreeCandidates
import V19LoggedCandidates

/-! Decompose an actual stopped witness outside the root candidates into
missed logged heavy leaves and failure of the public threshold formula. -/
namespace OwfCommit.V19SourceMiss

open NativeSenderOpening PrefixExecution ProverInstruments TwoPhaseCommitment V19PublicKey
open V19PrivateStopping V19OrderedArrival V19FirstHitContinuation V19SampledWitness
open scoped Classical ENNReal
noncomputable section

/-- Event probability with every outcome left at its original PMF weight. -/
def mass {X : Type} (μ : PMF X) (event : X → Prop) : ℝ :=
  (((μ.map fun x => decide (event x)) true).toReal)

private theorem event_sum {X : Type} (μ : PMF X) (e : X → Prop) :
    (μ.map (fun x => decide (e x))) true = ∑' x, if e x then μ x else 0 := by
  rw [PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases yes : e x <;> simp [yes]

/-- A union bound only needs the deterministic cover on the actual sample
support. This leaves failed and aborted trials in the distribution. -/
theorem mass_le_sum {X J : Type} [Fintype J] (μ : PMF X) (e : X → Prop) (pieces : J → X → Prop)
    (cover : ∀ x ∈ μ.support, e x → ∃ j, pieces j x) :
    mass μ e ≤ ∑ j, mass μ (pieces j) := by
  let π := fun j => (μ.map (fun x => decide (pieces j x))) true
  have bound : (μ.map (fun x => decide (e x))) true ≤ ∑ j, π j := by
    rw [event_sum]
    simp_rw [π,event_sum]
    calc
      _ ≤ ∑' x, ∑ j, if pieces j x then μ x else 0 := by
        apply ENNReal.tsum_le_tsum
        intro x
        by_cases inside : x ∈ μ.support
        · by_cases yes : e x
          · obtain ⟨j,hj⟩ := cover x inside yes
            simpa only [yes,hj,ite_true] using
              (Finset.single_le_sum (f := fun j => if pieces j x then μ x else 0)
                (fun _ _ => zero_le) (Finset.mem_univ j))
          · simp [yes]
        · have zero : μ x = 0 := not_ne_iff.mp (mt (PMF.mem_support_iff _ _).mpr inside)
          simp [zero]
      _ = ∑' x, ∑' j : J, if pieces j x then μ x else 0 := by simp only [tsum_fintype]
      _ = ∑' j : J, ∑' x, if pieces j x then μ x else 0 := ENNReal.tsum_comm
      _ = _ := tsum_fintype _
  have fin : ∀ j : J, π j ≠ ⊤ := fun j => (μ.map (fun x => decide (pieces j x))).apply_ne_top _
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => fin j)) bound
  rw [ENNReal.toReal_sum (fun j _ => fin j)] at h
  exact h

section Prefix

variable {C : Circuit} (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
private abbrev P₀ := R.protocol A.copies.protocol

private theorem suffix_prefix (start : Option (Native (C := C) A n R)) (offset len : ℕ)
    {last : Native (C := C) A n R}
    (seen : some last ∈ (V19FirstHitContinuation.suffix A n R offset start len).support) :
    ∃ first : Native (C := C) A n R, start = some first ∧ first.transcript <+: last.transcript := by
  induction len generalizing last with
  | zero =>
    have eq := (PMF.mem_support_pure_iff _ _).mp seen
    exact ⟨last,eq.symm,List.prefix_refl _⟩
  | succ len ih =>
    obtain ⟨old,entered,stage⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    cases old with
    | none => simp [Process.advance] at stage
    | some before =>
      obtain ⟨first,eq,included⟩ := ih entered
      change some last ∈ (((C.send (offset+len) before.transcript before.control).run before.state).map
        (reply C (P₀ A R) n (R.valid n) before)).support at stage
      obtain ⟨out,_,report⟩ := (PMF.mem_support_map_iff _ _ _).mp stage
      rcases out with _ | ⟨packet,control,ρ⟩
      · cases report
      · let extended := before.transcript ++ [(packet,(P₀ A R).reply n before.tape before.transcript packet)]
        change (if R.valid n extended = true then
          some (⟨before.tape,extended,control,ρ⟩ : Native (C := C) A n R) else none) = some last at report
        by_cases live : R.valid n extended = true
        · simp only [live,ite_true] at report
          obtain rfl := Option.some.inj report
          exact ⟨first,eq,included.trans (List.prefix_append _ _)⟩
        · simp only [live] at report
          contradiction

end Prefix

section Native

open V19KeyInjection V19BranchExecution V19ResampledTrial

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
private abbrev Terminal := Native (C := C) (A I f) n R
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

omit normal in
private theorem native_prefix (m : Saved D) (tape : Tape (A I f) n) {p : Terminal (C := C) I f R n}
    (seen : some p ∈ (V19OrderedFresh.unfilteredTerminal I f D R n i tape (some m)).support) :
    ∃ keyPacket, (m.transcript ++ [(m.emission.digest,keyPacket)]) <+: p.transcript := by
  let key := wire (A I f) n R tape m.transcript m.emission.digest
  unfold V19OrderedFresh.unfilteredTerminal at seen
  cases ready : complete D (A I f) n R tape (some m) with
  | none => simp [ready] at seen
  | some next =>
    simp only [ready] at seen
    obtain ⟨o,_,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨prior,current,included⟩ := suffix_prefix (A I f) n R _ _ _ after
    have arrived : next.transcript <+: prior.transcript := by
      cases o with
      | none => cases current
      | some msg =>
        unfold V19RecordingTransfer.unfilteredPosition at current
        simp only [Option.bind_some,answer] at current
        split at current
        · obtain rfl := Option.some.inj current
          exact List.prefix_append _ _
        · cases current
    have nextWire : next.transcript = m.transcript ++ [(m.emission.digest,key)] := by
      simp only [complete,answer] at ready
      split at ready
      · obtain rfl := Option.some.inj ready
        rfl
      · contradiction
    exact ⟨key,nextWire ▸ arrived.trans included⟩

omit D normal in
private theorem report_transcript (p : Option (Terminal (C := C) I f R n)) {q : Report C (F.width n)}
    (seen : some q ∈ (sampleTerminal I f C R n i L negate positive p).support) :
    ∃ live : Terminal (C := C) I f R n, p = some live ∧ live.transcript = q.transcript := by
  cases p with
  | none => simp [sampleTerminal] at seen
  | some p =>
    cases parsed : V19SecondReadout.parse (A I f) R C n i p with
    | none => simp [sampleTerminal,parsed] at seen
    | some row =>
      simp only [sampleTerminal,parsed] at seen
      obtain ⟨o,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
      rcases o with _ | ⟨b,j⟩
      · cases read
      · change (V19UnlistedOpening.publicWord row positive).map (fun w =>
          ⟨p.transcript,p.control,b,V19SecondReadout.Row.system _ j,w⟩) = some q at read
        cases field : V19UnlistedOpening.publicWord row positive with
        | none => simp only [field,Option.map_none] at read; contradiction
        | some w =>
          simp only [field,Option.map_some] at read
          exact ⟨p,rfl,congrArg Report.transcript (Option.some.inj read)⟩

/-- The report of an actual native sampled witness extends the identical
mask exchange. This property does not condition on the word or key. -/
theorem sample_prefix (m : Saved D) {q : Report C (F.width n)}
    (seen : some q ∈ (sample I f R n i normal L negate positive D m).support) :
    ∃ keyPacket, (m.transcript ++ [(m.emission.digest,keyPacket)]) <+: q.transcript := by
  obtain ⟨key,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨second,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨later,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨p,started,reported⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨live,rfl,same⟩ := report_transcript I f R n i L negate positive p reported
  rw [← same]
  exact native_prefix I f D R n i m (keyTape I f n i normal key second later) started

/-- The actual fresh lookahead reads from the same emitted mask packet. -/
theorem lookahead_prefix {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
    (plan : RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
    (t : Transcript) (mask : Message) (c : C.Control) (memory : D.Memory) (ρ : State C.memory)
    {z} {q : Report C (F.width n)}
    (live : (z,some q) ∈ (V19LookaheadWitness.experiment I f D R n i normal L negate positive W
      plan t mask c memory ρ).support) :
    ∃ keyPacket, (t ++ [(mask,keyPacket)]) <+: q.transcript := by
  obtain ⟨_,_,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨report,seen,same⟩ := (PMF.mem_support_map_iff _ _ _).mp next
  obtain ⟨_,rfl⟩ := Prod.mk.inj same
  exact sample_prefix I f D R n i normal L negate positive _ seen

end Native

section Wire

variable (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n))

/-- The first block of the copy at the mask clock has already been sent. -/
def firstWire (t : Transcript) : Transcript := t.drop (i.val * A.copies.span n)

private theorem room : A.firstRounds n + 1 < A.copies.span n := by
  change A.firstRounds n+1 < A.firstRounds n+3+A.secondRounds n+1
  omega

private theorem copy_after_mask {t transcript : Transcript} {mask key : Message}
    (clock : t.length = V19PreKeyExecution.boundary A n i)
    (seen : (t ++ [(mask,key)]) <+: transcript) :
    ∃ rest, A.copies.readCopy n transcript i = firstWire A n i t ++ (mask,key) :: rest ∧
      (firstWire A n i t).length = A.firstRounds n := by
  obtain ⟨tail,rfl⟩ := seen
  let offset := i.val * A.copies.span n
  have clock' : t.length = offset + A.firstRounds n := clock
  have le : offset ≤ t.length := by omega
  have size : (t.drop offset).length = A.firstRounds n := by rw [List.length_drop,clock']; omega
  have more : A.firstRounds n < A.copies.span n := by have := room A n; omega
  unfold SharedCommitment.Copies.readCopy
  change ∃ rest, ((((t ++ [(mask,key)]) ++ tail).drop offset).take (A.copies.span n)) =
    t.drop offset ++ (mask,key) :: rest ∧ (t.drop offset).length = A.firstRounds n
  rw [List.append_assoc,List.drop_append,Nat.sub_eq_zero_of_le le,List.drop_zero,
    List.take_append,size]
  have cut : A.copies.span n - A.firstRounds n = (A.copies.span n - (A.firstRounds n+1))+1 := by omega
  rw [cut]
  simp [List.take_of_length_le (show (t.drop offset).length ≤ A.copies.span n by omega)]

theorem firstWire_eq {t transcript : Transcript} {mask key : Message}
    (clock : t.length = V19PreKeyExecution.boundary A n i)
    (seen : (t ++ [(mask,key)]) <+: transcript) :
    CopySetup.firstPart (r₁ := A.firstRounds n) (A.copies.readCopy n transcript i) = firstWire A n i t := by
  obtain ⟨rest,same,size⟩ := copy_after_mask A n i clock seen
  rw [CopySetup.firstPart,same,← size,List.take_left]

theorem mask_decode {t transcript : Transcript} {mask key : Message}
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (clock : t.length = V19PreKeyExecution.boundary A n i)
    (seen : (t ++ [(mask,key)]) <+: transcript)
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n transcript i) = some head) :
    InteractiveHashing.decodeBits (A.inputPred n+1) mask = some head.mask := by
  obtain ⟨rest,same,size⟩ := copy_after_mask A n i clock seen
  have drop : (A.copies.readCopy n transcript i).drop (A.firstRounds n) = (mask,key) :: rest := by
    rw [same,← size,List.drop_left]
  unfold CopySetup.parseHeader at parsed
  rw [drop] at parsed
  rcases rest with _ | ⟨⟨hash,packet⟩,rest⟩
  · cases parsed
  rcases packet with _ | ⟨bit,_ | ⟨extra,packet⟩⟩
  · cases parsed
  · cases hm : InteractiveHashing.decodeBits (A.inputPred n+1) mask with
    | none => simp [hm] at parsed
    | some m =>
      cases hk : InteractiveHashing.decodeBits (A.setup n).keyWidth key with
      | none => simp [hm,hk] at parsed
      | some k =>
        by_cases fits : hash.length = (A.setup n).outputWidth
        · simp only [hm,hk,fits,ite_true] at parsed
          obtain rfl := Option.some.inj parsed
          rfl
        · simp [hm,hk,fits] at parsed
  · cases parsed

end Wire

section Events

open HonestOpening NativeHonestTree NativeTape.Reader V19TreeCandidates

private theorem source_of_observed {layout : Shape} {first : FirstTree} {id : ℕ}
    {record : NodeRecord} {y : Message} (seen : ObservedLeaf layout first id record y) :
    id ∈ (firstSources layout).map Prod.fst := by
  induction seen with
  | here => simp [firstSources]
  | child parent p q children record opened j seen ih =>
    obtain ⟨job,jobMem,jobId⟩ := List.mem_map.mp ih
    exact List.mem_map.mpr ⟨job,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,jobMem⟩,jobId⟩

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (R : PublicStop.Rule) (n : ℕ)
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true) (positive : 1 ≤ n)
private abbrev layout := V19SourceClock.shape I.wire f n normal i
private abbrev Reports := Option (Report C (F.width n))

/-- Only the source job IDs of this actual selected copy are included. -/
def sourceIds : Finset ℕ := ((firstSources (layout I f n i normal)).map Prod.fst).toFinset

/-- The first tree is obtained by checking the word at the very basis
coordinate read by the native reflection. -/
def checkedFirst (q : Report C (F.width n)) (first : FirstTree) : Prop :=
  ∃ p : Position C (R.protocol (A I f).copies.protocol) n,
    p.transcript = q.transcript ∧ p.control = q.control ∧
    ∃ row : V19SecondReadout.Row (A I f) R n i (localTest C (R.protocol (A I f).copies.protocol) n p),
      V19SecondReadout.parse (A I f) R C n i p = some row ∧
      ∃ (w : Message) (O : row.Checked (!q.initialBit) w),
        (A I f).copies.copyWitness n (C.witness q.transcript q.control q.basis) i = some w ∧
        q.word = NativeTrialCoupling.castWord (V19Grid.inputWidth I.wire f n positive) O.σ ∧
        first = FirstTree.ofTree O.tree

theorem checkedFirst_of_valid {q : Report C (F.width n)}
    (h : Valid I f C R n i positive q) : ∃ first, checkedFirst I f R n i positive q first := by
  obtain ⟨p,transcript,control,row,parsed,w,_,O,_,word,value,_,_⟩ := h
  exact ⟨FirstTree.ofTree O.tree,p,transcript,control,row,parsed,w,O,word,value,rfl⟩

variable (heavy : ℕ → NodeRecord → Message → Prop) (saved : ℕ → Finset Message)

/-- A specific observed heavy leaf has an index missing from its logged list. -/
def heavyMiss (id : ℕ) (report : Reports (C := C) (F := F) n) : Prop :=
  ∃ q, report = some q ∧ ∃ first, checkedFirst I f R n i positive q first ∧
    ∃ p y, ObservedLeaf (layout I f n i normal) first id p y ∧ heavy id p y ∧ p.index ∉ saved id

/-- The reflected report succeeds but its checked first opening fails the
public threshold formula applied to the protected heavy marks. -/
def thresholdFailure (report : Reports (C := C) (F := F) n) : Prop :=
  ∃ q, report = some q ∧ ∃ first, checkedFirst I f R n i positive q first ∧
    ¬formula I.wire f n normal i heavy first

def rootCandidates (t : Transcript) (mask : Message) : Finset (Bits (F.width n)) :=
  masked I.wire f n normal i positive (firstWire (A I f) n i t) mask saved

def outside {N : ℕ} (S : Finset (Bits (F.width N))) (report : Option (Report C (F.width N))) : Prop :=
  ∃ q, report = some q ∧ q.word ∉ S

private theorem outside_cover {t : Transcript} {mask : Message} {q : Report C (F.width n)}
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (valid : Valid I f C R n i positive q)
    (missing : q.word ∉ rootCandidates I f n i normal positive saved t mask) :
    thresholdFailure I f R n i normal positive heavy (some q) ∨
      ∃ id ∈ sourceIds I f n i normal, heavyMiss I f R n i normal positive heavy saved id (some q) := by
  obtain ⟨first,actual⟩ := checkedFirst_of_valid I f R n i positive valid
  by_cases formulaH : formula I.wire f n normal i heavy first
  · right
    by_contra! absent
    have formulaS : formula I.wire f n normal i (fun id p _ => p.index ∈ saved id) first := by
      refine formula_mono_onLeaves I.wire f n normal i first (fun id p y leaf isHeavy => ?_) formulaH
      by_contra notSaved
      have listed : id ∈ sourceIds I f n i normal := List.mem_toFinset.mpr (source_of_observed leaf)
      exact absent id listed ⟨q,rfl,first,actual,p,y,leaf,isHeavy,notSaved⟩
    obtain ⟨p,transcript,control,row,parsed,w,O,word,value,rfl⟩ := actual
    have reportWire : row.transcript = q.transcript := (row.transcript_eq q.basis).symm.trans transcript
    obtain ⟨key,seen⟩ := extended
    rw [← reportWire] at seen
    have W := firstWire_eq (A I f) n i clock seen
    have M := CopySetup.decodeBits_word (mask_decode (A I f) n i clock seen row.header)
    have inList := (V19TreeCandidates.checked_mem I.wire f n i row O positive saved formulaS).2
    change NativeTrialCoupling.castWord (V19Grid.inputWidth I.wire f n positive) O.σ ∈
      masked I.wire f n normal i positive (CopySetup.firstPart (r₁ := (A I f).firstRounds n) row.wire)
        (List.ofFn row.head.mask) saved at inList
    exact missing (by simpa only [rootCandidates,value,← W,M] using inList)
  · exact Or.inl ⟨q,rfl,first,actual,formulaH⟩

private theorem outside_le_on_reports {X : Type} (μ : PMF X) (report : X → Reports (C := C) (F := F) n)
    (t : Transcript) (mask : Message)
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (reports : ∀ x ∈ μ.support, ∀ q, report x = some q →
      Valid I f C R n i positive q ∧ ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    mass μ (fun x => outside (N := n) (rootCandidates I f n i normal positive saved t mask) (report x)) ≤
      (∑ j : sourceIds I f n i normal,
        mass μ (fun x => heavyMiss I f R n i normal positive heavy saved j.val (report x))) +
      mass μ (fun x => thresholdFailure I f R n i normal positive heavy (report x)) := by
  let pieces : Option (sourceIds I f n i normal) → X → Prop := fun j x =>
    match j with
    | none => thresholdFailure I f R n i normal positive heavy (report x)
    | some id => heavyMiss I f R n i normal positive heavy saved id.val (report x)
  have h := mass_le_sum μ (fun x => outside (N := n) (rootCandidates I f n i normal positive saved t mask) (report x)) pieces
    (fun x hx ⟨q,out,missing⟩ => by
      obtain ⟨valid,extended⟩ := reports x hx q out
      rcases outside_cover I f R n i normal positive heavy saved clock extended valid missing with fail | ⟨id,listed,miss⟩
      · exact ⟨none,by simpa only [pieces,out] using fail⟩
      · exact ⟨some ⟨id,listed⟩,by simpa only [pieces,out] using miss⟩)
  simpa only [Fintype.sum_option,pieces,add_comm] using h

/-- The actual lookahead from an already sent mask. Every event uses the
same native report PMF, with no conditioning on acceptance or a leaf visit. -/
theorem outside_le (D : Recording C) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
    {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
    (plan : RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
    (t : Transcript) (mask : Message) (c : C.Control) (memory : D.Memory) (ρ : State C.memory)
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i) :
    let μ := V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask c memory ρ
    mass μ (fun x => outside (N := n) (rootCandidates I f n i normal positive saved t mask) x.2) ≤
      (∑ j : sourceIds I f n i normal,
        mass μ (fun x => heavyMiss I f R n i normal positive heavy saved j.val x.2)) +
      mass μ (fun x => thresholdFailure I f R n i normal positive heavy x.2) := by
  dsimp only
  refine outside_le_on_reports I f R n i normal positive heavy saved _ Prod.snd t mask clock ?_
  rintro ⟨z,o⟩ seen q eq
  obtain rfl : o = some q := eq
  exact ⟨V19LookaheadWitness.successful I f D R n i normal L negate positive W plan t mask c memory ρ seen,
    lookahead_prefix I f D R n i normal L negate positive W plan t mask c memory ρ seen⟩

/-- Instantiate the candidate lists by taking the actual log's first
positive entry for the corresponding native job, at that job's width. -/
theorem outside_le_fromLog (D : Recording C) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
    {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
    (plan : RecorderInstrument.Plan Ω E (Bits (F.width n)) C.memory)
    (t : Transcript) (mask : Message) (c : C.Control) (memory : D.Memory) (ρ : State C.memory)
    {sites T padded estimates seeds indices fingerprints : ℕ} {Image : Type}
    (sets : Fin sites → Fin indices → Finset Image) (fingerprint : Fin seeds → Image → Fin fingerprints)
    (raw : V19RawSource.Raw T padded estimates seeds indices fingerprints)
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i) :
    let μ := V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask c memory ρ
    let logWords := V19LoggedCandidates.fromLog (firstSources (layout I f n i normal)) sets fingerprint raw
    mass μ (fun x => outside (N := n) (rootCandidates I f n i normal positive logWords t mask) x.2) ≤
      (∑ j : sourceIds I f n i normal,
        mass μ (fun x => heavyMiss I f R n i normal positive heavy logWords j.val x.2)) +
      mass μ (fun x => thresholdFailure I f R n i normal positive heavy x.2) :=
  outside_le I f R n i normal positive heavy _ D L negate W plan t mask c memory ρ clock

/-- A missed heavy index comes from a valid local IH record on the
actual source wire, with the observed padded image as its checked label. -/
theorem heavyMiss_wire {t : Transcript} {mask : Message} {id : ℕ} {q : Report C (F.width n)}
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript)
    (miss : heavyMiss I f R n i normal positive heavy saved id (some q)) :
    ∃ p y N, (id,N) ∈ firstSources (layout I f n i normal) ∧ N.validRecord p = true ∧
      labelMatches ((A I f).primitives n) p y = true ∧ heavy id p y ∧ p.index ∉ saved id ∧
      nodeWire (layout I f n i normal) ((firstWire (A I f) n i t).take
        (NativeTreeProtocol.clock (firstSources (layout I f n i normal)))) id = some p.transcript := by
  obtain ⟨other,eq,first,actual,leafRecord,y,leaf,isHeavy,absent⟩ := miss
  obtain rfl := Option.some.inj eq
  obtain ⟨p,transcript,control,row,parsed,w,O,word,value,rfl⟩ := actual
  have reportWire : row.transcript = q.transcript := (row.transcript_eq q.basis).symm.trans transcript
  obtain ⟨key,seen⟩ := extended
  rw [← reportWire] at seen
  have wire := firstWire_eq (A I f) n i clock seen
  obtain ⟨N,job,valid,localWire⟩ := observed_leaf_wire I.wire f n i row O leaf
  have checked := ((A I f).setup n).decoded_branch2
    (V19SecondReadout.Row.code (A := A I f) (n := n) (i := i)) O.decoded
  have verify := NativeTreeOpening.verified_first checked.2.2.2.2.2.2
  refine ⟨leafRecord,y,N,job,valid,leaf.label verify,isHeavy,absent,?_⟩
  rw [← wire]
  exact localWire

end Events

section Physical

open ClassicalInteraction HonestOpening NativeTape.Reader RecorderInstrument

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints
private abbrev Src := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
private abbrev Mask := V19PostMaskCut.Masked C (V19OrderedRecorder.Memory F (A I f) n W
  (Src (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints) (sites := sites)))
private abbrev rule := V19Abort.rule I.wire f

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
    (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds) (indices := indices)
      (fingerprints := fingerprints) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((A I f).componentsPred n + 1)) (i : Copy I f n)

private abbrev op := V19NativeCoverage.physicalOps I f C n ops
private abbrev initial := V19NativeCoverage.rawInit I f n init (sites := sites)
private abbrev root := V19NativeCoverage.rawBase I f C n base (sites := sites)
local notation "Op" => (op I f C n ops)
local notation "Init" => (initial I f n init (sites := sites))
local notation "Root" => (root I f C n base (sites := sites))
local notation "M₀" => (Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
local notation "D₀" => (V19GuardedTransfer.recorder I f C n normal Op Init Root some (W := W) component)
local notation "μ₀" => (V19RootCoverage.preRootLaw I f C n normal Op Init Root component i (W := W))
local notation "e₀" => (V19RootCoverage.preRootIndex I f C n normal Op Init Root component i (W := W))

/-- The clock is fixed by the reached physical mask, with aborts still
present in the pre-root law. -/
theorem preRoot_clock {m : M₀} (seen : some m ∈ (μ₀).support) :
    m.transcript.length = V19PreKeyExecution.boundary (A I f) n i := by
  unfold V19RootCoverage.preRootLaw at seen
  obtain ⟨past,_,seenAtMask⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  let tape := V19FutureTape.join (A I f) n i (V19FutureTape.firstWidth_le I.wire f n normal i) true past
    (V19FutureTape.blankFuture (A I f) n i (V19ResampledTrial.width I f n i normal))
  let choose : Predicate D₀ (A I f) n := fun i t y m => V19ScheduledRecorder.choose I f n i t y m.lists
  let active := componentActive (A I f) n component
  have same : (V19RootCoverage.sendAtMask I f C n normal Op Init Root component i (W := W)) =
      (fun o : Option (Row D₀) => o.elim (PMF.pure none) fun p =>
        V19PostMaskCut.sendMask (V19PreKeyExecution.boundary (A I f) n i) p.transcript (p.control,p.state) p.memory) := by
    funext o
    cases o <;> rfl
  have reached : some m ∈ (V19PostMaskCut.maskLaw (A I f) n (rule I f) D₀ choose active i tape).support := by
    change some m ∈ ((pruned D₀ (A I f) n (rule I f) choose tape active).run
      (V19PreKeyExecution.boundary (A I f) n i) |>.bind
      (V19RootCoverage.sendAtMask I f C n normal Op Init Root component i (W := W))).support at seenAtMask
    rw [same] at seenAtMask
    have kernel : V19PostMaskCut.maskLaw (A I f) n (rule I f) D₀ choose active i tape =
        ((pruned D₀ (A I f) n (rule I f) choose tape active).run
          (V19PreKeyExecution.boundary (A I f) n i)).bind
          (fun o => o.elim (PMF.pure none) fun p => V19PostMaskCut.sendMask
            (V19PreKeyExecution.boundary (A I f) n i) p.transcript (p.control,p.state) p.memory) := by
      dsimp only [V19PostMaskCut.maskLaw]
      apply congrArg (PMF.bind _)
      funext o
      cases o <;> rfl
    rwa [kernel]
  exact V19PostMaskCut.maskLaw_clock (A I f) n (rule I f) D₀ choose active i tape reached

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  (heavy : Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) →
    ℕ → NodeRecord → Message → Prop)
  (sets : Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) →
    Fin sites → Fin indices → Finset Image)
  (fingerprint : Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints) →
    Fin seeds → Image → Fin fingerprints)

/-- The same candidate list can be used in the upper bound on the opening
gap and in the physical probability charged to the missing indices. -/
def physicalCandidates (m : M₀) : Finset (Bits (F.width n)) :=
  rootCandidates I f n i normal positive (V19LoggedCandidates.fromLog
    (firstSources (layout I f n i normal)) (sets m) (fingerprint m) (V19RawSource.erase (m.memory.sources i)))
    m.transcript m.packet

private abbrev lookahead (m : M₀) := V19LookaheadWitness.experiment I f D₀ (rule I f) n i normal L negate positive W
  (Root i m.transcript m.packet m.control (m.memory.sources i)) m.transcript m.packet m.control m.memory m.state

/-- Mask and source aborts have zero score, with their original weights. -/
def physicalOutside : ℝ :=
  V19MarkedMass.mean μ₀ e₀ fun m => m.elim 0 fun z =>
    mass (lookahead I f C n normal ops init base component i L negate positive z) (fun x =>
      outside (N := n) (physicalCandidates I f C n normal i positive sets fingerprint z) x.2)

def physicalHeavyMiss (id : ℕ) : ℝ :=
  V19MarkedMass.mean μ₀ e₀ fun m => m.elim 0 fun z =>
    mass (lookahead I f C n normal ops init base component i L negate positive z) (fun x =>
      heavyMiss I f (rule I f) n i normal positive (heavy z)
        (V19LoggedCandidates.fromLog (firstSources (layout I f n i normal)) (sets z) (fingerprint z)
          (V19RawSource.erase (z.memory.sources i))) id x.2)

def physicalThresholdFailure : ℝ :=
  V19MarkedMass.mean μ₀ e₀ fun m => m.elim 0 fun z =>
    mass (lookahead I f C n normal ops init base component i L negate positive z) (fun x =>
      thresholdFailure I f (rule I f) n i normal positive (heavy z) x.2)

/-- The unconditional native source and mask experiment has the same
finite-leaf bound, weighted by the actual guarded prefix law. -/
theorem physical_outside_le :
    physicalOutside I f C n normal ops init base component i L negate positive sets fingerprint ≤
      (∑ j : sourceIds I f n i normal,
        physicalHeavyMiss I f C n normal ops init base component i L negate positive heavy sets fingerprint j.val) +
      physicalThresholdFailure I f C n normal ops init base component i L negate positive heavy := by
  unfold physicalOutside physicalHeavyMiss physicalThresholdFailure V19MarkedMass.mean
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum,← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have seen := (e₀ j).property
  cases reached : (e₀ j).val with
  | none => simp
  | some z =>
    rw [reached] at seen
    simp only [Option.elim_some]
    exact outside_le_fromLog I f (rule I f) n i normal positive (heavy z) D₀ L negate W
      (Root i z.transcript z.packet z.control (z.memory.sources i)) z.transcript z.packet z.control z.memory z.state
      (sets z) (fingerprint z) (V19RawSource.erase (z.memory.sources i))
      (preRoot_clock I f C n normal ops init base component i seen)

/-- The physical outside event is the one appearing in the public
recording bound on this component and repetition. -/
theorem physicalOutside_eq_witnessOutside (j : Fin ((A I f).repetitionsPred n + 1))
    (selected : i = V19MarkedDecomposition.componentCopies (A I f) n component j) :
    physicalOutside I f C n normal ops init base component i L negate positive sets fingerprint =
      V19PublicRecordingBound.witnessOutside I f C n normal ops init base negate
        (fun _ _ => physicalCandidates I f C n normal i positive sets fingerprint) L positive component j := by
  subst i
  unfold physicalOutside V19PublicRecordingBound.witnessOutside
  dsimp only
  congr 1
  funext m
  cases m with
  | none => rfl
  | some z =>
    simp only [Option.elim_some,mass,outside]
    congr 3
    funext x
    congr 1

/-- Under the already required native stopped-word law, the outside term
of the public recording bound is the same physical event. -/
theorem physicalOutside_eq_outsideMean
    (uses : V19NativeCoverage.NativeOnStops I f C n normal ops L negate positive init base (W := W))
    (j : Fin ((A I f).repetitionsPred n + 1))
    (selected : i = V19MarkedDecomposition.componentCopies (A I f) n component j) :
    physicalOutside I f C n normal ops init base component i L negate positive sets fingerprint =
      V19NativeCoverage.outsideMean I f C n normal Op Init Root component i
        (physicalCandidates I f C n normal i positive sets fingerprint) := by
  subst i
  exact (physicalOutside_eq_witnessOutside I f C n normal ops init base component _ L negate positive
    sets fingerprint j rfl).trans (V19PublicRecordingBound.witnessOutside_eq I f C n normal ops init base negate
      (fun _ _ => physicalCandidates I f C n normal _ positive sets fingerprint) L positive uses component j)

end Physical

end
end OwfCommit.V19SourceMiss
