import OwfCommit.Binding.GuardedJobIH
import OwfCommit.Recording.HeavySources.CapturedCut
import OwfCommit.Recording.HeavySources.SourceContinuation
import OwfCommit.Extraction.TreeSourceExtraction
import OwfCommit.Extraction.NativeIHLocalReplay

/-! The receiver's selected first-source job is an operational causal IH
visit on the native circuit, with its actual abort rule and posterior. -/
namespace OwfCommit.SelectedSourceIH

open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader
open TwoPhaseCommitment KeyInjection PrivateStopping NativeSenderOpening ProverInstruments
open scoped Classical ENNReal

open private OwfCommit.ExchangeGrammar.next_copy OwfCommit.ExchangeGrammar.localNext OwfCommit.ExchangeGrammar.next from OwfCommit.Trees.ExchangeGrammar

noncomputable section
open GuardedJobIH (pivotGuard)
open private OwfCommit.GuardedJobIH.pivotOffset OwfCommit.GuardedJobIH.pivotOffset_le OwfCommit.GuardedJobIH.row_guard from OwfCommit.Binding.GuardedJobIH

section Grammar

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)

private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n))
private abbrev shape := SourceCompletion.shape K f n normal i
abbrev copyStart := i.val * (A K f).copies.span n
private abbrev R := ExchangeGrammar.rule K f

/-- This is the actual sender check in the selected source job, at either
of its two wire clocks. The public grammar fixes the shape before any draw. -/
theorem senderOK_at_source (prior later : Jobs) (id : ℕ) (N : NodeSpec)
    (partition : firstSources (shape K f n normal i) = prior ++ (id,N) :: later)
    (pivot : ℕ) (early : pivot < N.challenges) (answer : Bool) (t : Transcript) (word : Message)
    (clock : t.length = copyStart K f n i + clock prior + 2*pivot + OwfCommit.GuardedJobIH.pivotOffset answer) :
    (R K f).senderOK n t word = pivotGuard answer word := by
  let T := A K f
  let offset := i.val * T.copies.span n
  let pre := t.take offset
  let loc := t.drop offset
  let sh := shape K f n normal i
  let inputs := prior
  let fmt := ExchangeGrammar.copyFormat sh (T.setup n)
  let rules := ExchangeGrammar.phaseRules inputs
  let delta := 2*pivot+OwfCommit.GuardedJobIH.pivotOffset answer
  have h := (ProtocolGrid.normal_iff K f n).mp normal
  have position : t.length = offset+NativeTreeProtocol.clock inputs+delta := by
    change t.length = offset+NativeTreeProtocol.clock inputs+2*pivot+OwfCommit.GuardedJobIH.pivotOffset answer at clock
    unfold delta
    omega
  have start : offset ≤ t.length := by rw [position]; omega
  have np : pre.length = offset := by rw [List.length_take,Nat.min_eq_left start]
  have ln : loc.length = rules.length+delta := by
    rw [List.length_drop,position]
    have same : rules.length = NativeTreeProtocol.clock inputs := ExchangeGrammar.phaseRules_length _
    omega
  have within : delta < N.rounds := by
    have bit := OwfCommit.GuardedJobIH.pivotOffset_le answer
    change 2*pivot+OwfCommit.GuardedJobIH.pivotOffset answer < 2*N.challenges
    omega
  have full : T.firstRounds n = rules.length + N.rounds + NativeTreeProtocol.clock (later ++ firstParents sh) := by
    have grammar := (ExchangeGrammar.grammarAt K f n h (T.copies.pair n i).1 (T.copies.pair n i).2).1.1
    change ProtocolGrid.firstClock sh = T.firstRounds n at grammar
    rw [← grammar]
    change NativeTreeProtocol.clock (firstSources sh ++ firstParents sh) = _
    change firstSources sh = prior ++ (id,N) :: later at partition
    rw [partition]
    change _ = (ExchangeGrammar.phaseRules inputs).length + _ + _
    rw [ExchangeGrammar.phaseRules_length]
    simp [NativeTreeProtocol.clock,inputs, Nat.add_assoc]
  have earlyLoc : loc.length < T.firstRounds n := by omega
  have fit : loc.length < T.copies.span n := by
    change loc.length < T.firstRounds n + 3 + T.secondRounds n+1
    omega
  have split : pre ++ loc = t := List.take_append_drop ..
  change (OwfCommit.ExchangeGrammar.next K f n t).senderOK word = _
  rw [← split,OwfCommit.ExchangeGrammar.next_copy K f n h i pre loc np fit]
  change ((fmt.next loc).senderOK word && ExchangeGrammar.openingGate (T.tree n _ _) (T.setup n) loc word) = _
  have gate : ExchangeGrammar.openingGate (T.tree n (T.copies.pair n i).1 (T.copies.pair n i).2)
      (T.setup n) loc word = true := by
    simp [ExchangeGrammar.openingGate,show loc.length ≠ T.firstRounds n+2 by omega]
  rw [gate,Bool.and_true]
  have listed (b : Bool) : ∃ tail, fmt.rules b = rules ++ ExchangeGrammar.rowRules N.challenges N.outputWidth 0 ++ tail := by
    have phases : ExchangeGrammar.phaseRules fmt.first =
        rules ++ ExchangeGrammar.rowRules N.challenges N.outputWidth 0 ++ ExchangeGrammar.phaseRules (later ++ firstParents sh) := by
      change ExchangeGrammar.phaseRules (firstSources sh ++ firstParents sh) = _
      change firstSources sh = prior ++ (id,N) :: later at partition
      rw [partition]
      simp [rules,inputs,ExchangeGrammar.phaseRules,List.flatMap_append,List.append_assoc]
    refine ⟨ExchangeGrammar.phaseRules (later ++ firstParents sh) ++
      [⟨fun w => w.length == fmt.outputWidth, fun w => w.length == fmt.keyWidth⟩,
        ⟨fun w => w.length == fmt.digestWidth, fun w => w.length == 1⟩] ++ fmt.remaining b, ?_⟩
    simp only [ExchangeGrammar.CopyFormat.rules,ExchangeGrammar.CopyFormat.openerPrefix,phases,List.append_assoc]
  obtain ⟨tail,listed⟩ := listed (fmt.choseSecond loc)
  unfold ExchangeGrammar.CopyFormat.next ExchangeGrammar.atExchange
  rw [ln,listed, List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [ExchangeGrammar.rowRules_length])]
  have actual := OwfCommit.GuardedJobIH.row_guard N.challenges N.outputWidth 0 pivot early answer word
  cases hit : (ExchangeGrammar.rowRules N.challenges N.outputWidth 0)[delta]? with
  | none => simp [delta,hit] at actual
  | some rule => simpa only [hit,Option.getD_some,Option.map_some,Option.some.injEq,delta] using actual

end Grammar

section Measured

open CausalIH
open GuardedJobIH (readJob wireState putMemory drive_tagged)
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (A K f).normal n = true)
  (i : Fin ((A K f).copies.count n)) (prior later : Jobs) (id : ℕ) (N : NodeSpec)

abbrev jobClock := copyStart K f n i + clock prior

variable (partition : firstSources (shape K f n normal i) = prior ++ (id,N) :: later)
include partition

/-- The actual sender and guard produce the same public IH transcript and
posterior on each fixed triangular receiver tape. -/
theorem fixed_tape_replay (coins : Rows N.challenges N.outputWidth) (p : Row D)
    (atClock : p.transcript.length = jobClock K f n i prior) :
    let j := jobClock K f n i prior
    (ParentCountingLaw.drive D (R K f) n j (rowReplies 0 coins) (some p)).map
      (readJob D N.challenges N.outputWidth 0 j) =
      (wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 j coins (wireState D p)).map
        (Option.map fun x => (x.1,putMemory D p.memory x.2)) := by
  dsimp only
  apply drive_tagged D (R K f) n N.challenges N.outputWidth 0 (jobClock K f n i prior)
    coins (wireState D p) p.memory atClock
  intro a early answer t msg _ time legal
  rwa [← senderOK_at_source K f n normal i prior later id N partition a early answer t msg time]

/-- This is the `NativeIHSource.Sender.run` of the actual guarded circuit,
including the complete decoded transcript on every surviving branch. -/
theorem job_sender (p : Row D) (atClock : p.transcript.length = jobClock K f n i prior) :
    let j := jobClock K f n i prior
    (ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 j (some p)).map
      (readJob D N.challenges N.outputWidth 0 j) =
      ((wireSender C ((R K f).valid n) j).run N.challenges N.outputWidth 0 (wireState D p)).map
        (Option.map fun x => (x.1,putMemory D p.memory x.2)) := by
  dsimp only
  rw [← ParentCountingLaw.freshRows_eq, wireSender_run, Nat.mul_zero, Nat.add_zero,
    PMF.map_bind, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext coins
  exact fixed_tape_replay K f D n normal i prior later id N partition coins p atClock

/-- Forgetting only the decoded IH transcript returns the same guarded row. -/
theorem job_sender_row (p : Row D) (atClock : p.transcript.length = jobClock K f n i prior) :
    let j := jobClock K f n i prior
    ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 j (some p) =
      ((wireSender C ((R K f).valid n) j).run N.challenges N.outputWidth 0 (wireState D p)).map
        (Option.map fun x => putMemory D p.memory x.2) := by
  dsimp only
  rw [← ParentCountingLaw.freshRows_eq, wireSender_run, Nat.mul_zero, Nat.add_zero,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext coins
  apply GuardedJobIH.drive_replay_from D (R K f) n N.challenges N.outputWidth 0
    (jobClock K f n i prior) coins (wireState D p) p.memory atClock
  intro a early answer t msg _ time legal
  rwa [← senderOK_at_source K f n normal i prior later id N partition a early answer t msg time]

end Measured

section Coins

open FreshParent (LeafPast sourceWidth tape blankParents layout)
open UnreadCoins (splitTree splitTree_first firstWidth_le)
open ParentJobCoins (wordLaw table_wordLaw replies_length)
open private OwfCommit.ParentJobCoins.first_ids from OwfCommit.Trees.ParentJobCoins
open private OwfCommit.FreshParent.repliesTo_congr from OwfCommit.Recording.Roots.FreshParent

private abbrev width (jobs : Jobs) := ParentJobCoins.width jobs

private def frontBits (a b : Jobs) (bits : Bits (width (a++b))) : Bits (width a) :=
  ProtocolGrid.prefixBits (Nat.le.intro (FreshParent.table_width_append a b).symm) bits

private theorem table_at_front (a b : Jobs) (bits : Bits (width (a++b))) (id : ℕ) (N : NodeSpec)
    (member : (id,N) ∈ a) :
    (table (a++b)).read bits id N = (table a).read (frontBits a b bits) id N := by
  induction a with
  | nil => simp at member
  | cons head a ih =>
    rcases head with ⟨h,M⟩
    let w := (rowTape M.challenges M.outputWidth).width
    let x := splitTape w (width (a++b)) bits
    let y := splitTape w (width a) (frontBits ((h,M)::a) b bits)
    have first : x.1 = y.1 := by
      funext j
      apply congrArg bits
      exact Fin.ext rfl
    have rest : frontBits a b x.2 = y.2 := by
      funext j
      apply congrArg bits
      exact Fin.ext rfl
    change insertRows h M ((rowTape M.challenges M.outputWidth).read x.1)
      ((table (a++b)).read x.2) id N =
      insertRows h M ((rowTape M.challenges M.outputWidth).read y.1)
      ((table a).read y.2) id N
    rw [first]
    by_cases matched : id = h ∧ M.challenges = N.challenges ∧ M.outputWidth = N.outputWidth
    · simp only [insertRows,dite_eq_left matched]
    · simp only [insertRows,dite_eq_right matched]
      rcases List.mem_cons.mp member with eq | next
      · cases eq
        exact (matched ⟨rfl,rfl,rfl⟩).elim
      · rw [ih x.2 next,rest]

private def sourceBits (s : Shape) {k : ℕ} (bits : Bits k) : Bits (width (firstSources s)) :=
  fun j => if h : j.val < k then bits ⟨j.val,h⟩ else false

private def FirstSourcePublic {H input a b u v : _} (s : Shape) (T : TreeCode H input a b u v) : Prop :=
  ∀ (bits : Bits v) (t : Transcript) (m : Message), t.length < clock (firstSources s) →
    T.firstReply bits t m = (repliesTo ((table (firstSources s)).read (sourceBits s bits)) (firstSources s))[t.length]?.getD []

private theorem source_changeClocks {H input a b a' b' u v : _} (s : Shape) (ha : a = a') (hb : b = b')
    (T : TreeCode H input a b u v) (h : FirstSourcePublic s T) :
    FirstSourcePublic s (ha ▸ hb ▸ T : TreeCode H input a' b' u v) := by
  cases ha
  cases hb
  exact h

private theorem normal_source {n d pred : ℕ} (f : Bits n → Bits d) (h : ThresholdParameters.output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool)
    (θ : ThresholdParameters.Grid n (pred+1)) :
    FirstSourcePublic (ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)) (ProtocolGrid.normalCode f h target mask θ) := by
  unfold ProtocolGrid.normalCode
  apply source_changeClocks
  intro bits t m early
  let s := ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)
  let a := firstSources s
  let b := firstParents s
  let fits := (ProtocolGrid.clock_width_agreement (d := d) θ (ProtocolGrid.firstVariant h) h (Nat.zero_lt_succ _)).2.2.le
  let tape := (splitTape (width (a++b)) (width (secondOrder s)) (ProtocolGrid.prefixBits fits bits)).1
  have sub : frontBits a b tape = sourceBits s bits := by
    funext j
    have inside : j.val < width (a++b) := by
      rw [show width (a++b) = width a + width b from FreshParent.table_width_append a b]
      exact j.isLt.trans_le (Nat.le_add_right _ _)
    have outside : j.val < (receiver (ProtocolGrid.normalShape d pred h)).width := inside.trans_le ((Nat.le_add_right _ (width (secondOrder s))).trans fits)
    unfold sourceBits
    rw [dite_eq_left outside]
    apply congrArg bits
    exact Fin.ext rfl
  let row := (table (a++b)).read tape
  have first : repliesTo row a = repliesTo ((table a).read (sourceBits s bits)) a := by
    apply OwfCommit.FreshParent.repliesTo_congr
    intro j mem
    rw [← sub]
    exact table_at_front a b tape j.1 j.2 mem
  change (repliesTo row (a++b))[t.length]?.getD [] = _
  simp only [repliesTo,List.flatMap_append] at *
  rw [List.getElem?_append_left (by
    change t.length < (repliesTo row a).length
    rwa [replies_length]),first]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (A K f).normal n = true) (i : Fin ((A K f).copies.count n))

abbrev jobs := firstSources (shape K f n normal i)

theorem jobs_nodup : ((jobs K f n normal i).map Prod.fst).Nodup := by
  let h := (ProtocolGrid.normal_iff K f n).mp normal
  let θ := ProtocolGrid.thresholdAt K f n h ((A K f).copies.pair n i).1
  exact (List.nodup_append.mp (OwfCommit.ParentJobCoins.first_ids (d := d n) θ h)).1

private theorem selected_source : FirstSourcePublic (shape K f n normal i)
    ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2) := by
  let h := (ProtocolGrid.normal_iff K f n).mp normal
  exact ProtocolGrid.threshold_induction K f n h ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2
    (fun θ {_ _ _ _ _ _} T => FirstSourcePublic (ThresholdParameters.tree (d n) θ h (Nat.zero_lt_succ _)) T)
    (normal_source (f n) h (K.target n) ToeplitzMask.bitHash)

/-- Source reply words in the order and width of the actual receiver tape. -/
def words (coin : Bits (sourceWidth K f n normal i)) : List Message :=
  repliesTo ((table (jobs K f n normal i)).read coin) (jobs K f n normal i)

theorem words_law :
    (PMF.uniformOfFintype (Bits (sourceWidth K f n normal i))).map (words K f n normal i) =
      wordLaw (jobs K f n normal i) := by
  have law := table_wordLaw _ (jobs_nodup K f n normal i)
  rwa [NativeTape.Reader.law,PMF.map_comp] at law

private theorem read_selected (leaf : LeafPast K f n normal i) (parent : FreshParent.Parents K f n normal i) :
    let r := tape K f n normal i leaf parent
    let u := ((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n r i)
    sourceBits (shape K f n normal i) u = leaf.1 := by
  let r := tape K f n normal i leaf parent
  let u := ((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n r i)
  let fit := FreshParent.sourceWidth_le K f n normal i
  let full := firstWidth_le K f n normal i
  let v := (splitTree fit).symm (leaf.1,parent)
  have split : (splitTree full u).1 = v := congrArg Prod.fst
    (UnreadCoins.join_selected (A K f) n i full true ((layout K f n normal i).symm (leaf,parent)) _).2.2
  funext j
  have valid : j.val < (A K f).treeReceiver n := j.isLt.trans_le (fit.trans full)
  unfold sourceBits
  rw [dite_eq_left valid]
  have bit := congrFun split (Fin.castLE fit j)
  have head := congrFun (congrArg Prod.fst ((splitTree fit).apply_symm_apply (leaf.1,parent))) j
  rw [splitTree_first] at head bit
  exact (congrArg u (Fin.ext rfl) |>.trans bit).trans head

/-- Before the capture clock, the guarded native receiver uses exactly the
selected source words, including on histories that fail its public guard. -/
theorem reply_word (R : PublicStop.Rule) (leaf : LeafPast K f n normal i)
    (parent : FreshParent.Parents K f n normal i) (t : Transcript) (m : Message)
    (late : copyStart K f n i ≤ t.length) (early : t.length < SourceCompletion.boundary K f n normal i) :
    wire (A K f) n R (tape K f n normal i leaf parent) t m =
      if R.valid n t && R.senderOK n t m then
        (words K f n normal i leaf.1)[t.length-copyStart K f n i]?.getD [] else [] := by
  let S := A K f
  let off := copyStart K f n i
  let pre := t.take off
  let loc := t.drop off
  let r := tape K f n normal i leaf parent
  have plen : pre.length = off := by rw [List.length_take,Nat.min_eq_left late]
  have llen : loc.length = t.length - off := List.length_drop ..
  have src : loc.length < clock (jobs K f n normal i) := by
    change t.length < off + clock (jobs K f n normal i) at early
    omega
  have cut := SourceCompletion.boundary_le_preKey K f n normal i
  change off + clock (jobs K f n normal i) ≤ off + S.firstRounds n at cut
  have inFirst : loc.length < S.firstRounds n := by omega
  have room : loc.length < S.copies.span n := by
    change loc.length < S.firstRounds n + 3 + S.secondRounds n + 1
    omega
  let u := (S.setup n).receiverTreeTape (S.copies.receiverTape n r i)
  have native := selected_source K f n normal i u loc m src
  rw [read_selected K f n normal i leaf parent,llen] at native
  have split : pre ++ loc = t := List.take_append_drop ..
  rw [← split]
  change (R.protocol S.copies.protocol).reply n r (pre++loc) m = _
  simp only [PublicStop.Rule.protocol,S.copies.reply_at_copy n normal _ i pre loc plen room m]
  congr 1
  change (S.setup n).replyWire (S.tree n _ _) _ loc m = _
  simp only [CopySetup.replyWire,inFirst,ite_true]
  simpa only [split,words] using native

end Coins

section Capture

open PrefixExecution OrderedRecorder BranchExecution PublicHashKey RecorderInstrument NativeCoverage
open FreshParent (LeafPast EarlierCases sourceWidth tape blankParents)
open ParentCountingLaw (drive freshJobs freshRows)
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.ParentCountingLaw.choose
  OwfCommit.ParentCountingLaw.step_clock from OwfCommit.Binding.SecondPhase.ParentCountingLaw
open private OwfCommit.SourceCompletion.digest_lt_end from OwfCommit.Trees.SourceCompletion
open private OwfCommit.FreshParent.keep_ordinary from OwfCommit.Recording.Roots.FreshParent
open private OwfCommit.GuardedJobIH.bind_supported OwfCommit.GuardedJobIH.drive_abort from OwfCommit.Binding.GuardedJobIH

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I.wire f).normal n = true)
  {W T sites padded estimates seeds indices range : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Raw := RawSource.Raw T padded estimates seeds indices range

variable (ops : Fin ((A I.wire f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices range (Bits (d n)))
  (init : Fin ((A I.wire f).copies.count n) → Raw (T := T) (padded := padded) (estimates := estimates)
    (seeds := seeds) (indices := indices) (range := range))
  (base : Fin ((A I.wire f).copies.count n) → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (range := range) → Plan Ω E (Bits (F.width n)) C.memory)
  (component : Fin ((A I.wire f).componentsPred n+1)) (i : Fin ((A I.wire f).copies.count n))

local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f C n normal ops init base (W := W) component)
local notation "S₀" => (A I.wire f)
local notation "R₀" => (R I.wire f)
local notation "clock₀" => (SourceClock.native I.wire f n normal)
local notation "active₀" => (componentActive S₀ n component)
local notation "choose₀" => (OwfCommit.ParentCountingLaw.choose I f C n normal
  (physicalOps I f C n ops) (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites)) (W := W) component)
local notation "begin₀" => (copyStart I.wire f n i)
local notation "end₀" => (SourceCompletion.boundary I.wire f n normal i)
local notation "proc₀" => (fun r => pruned D₀ S₀ n R₀ choose₀ r active₀)

include normal in
private theorem before_no_source {j : ℕ} (late : begin₀ ≤ j) (early : j < end₀) :
    sourceAt S₀ n clock₀ j = none := by
  cases found : sourceAt S₀ n clock₀ j with
  | none => rfl
  | some k =>
    have eq : SourceCompletion.boundary I.wire f n normal k = j := sourceAt_some S₀ n clock₀ found
    by_cases old : k.val < i.val
    · have endBefore := (SourceCompletion.boundary_lt_end I.wire f n normal k).trans_le
        (Nat.mul_le_mul_right ((S₀).copies.span n) (Nat.succ_le_of_lt old))
      exact (Nat.not_lt_of_ge late (eq ▸ endBefore)).elim
    · have ge := Nat.le_of_not_gt old
      rcases Nat.eq_or_lt_of_le ge with same | later
      · obtain rfl := Fin.ext same
        exact (early.ne eq.symm).elim
      · have order := SourceCompletion.boundary_lt_of_copy_lt I.wire f n normal later
        exact (Nat.not_lt_of_ge early.le (eq ▸ order)).elim

include normal in
private theorem before_no_digest {j : ℕ} (late : begin₀ ≤ j) (early : j ≤ end₀) :
    scheduled S₀ n j = none := by
  cases found : scheduled S₀ n j with
  | none => rfl
  | some k =>
    have eq := scheduled_some S₀ n found
    by_cases old : k.val < i.val
    · have endBefore := (OwfCommit.SourceCompletion.digest_lt_end I.wire f n k).trans_le
        (Nat.mul_le_mul_right ((S₀).copies.span n) (Nat.succ_le_of_lt old))
      exact (Nat.not_lt_of_ge late (eq ▸ endBefore)).elim
    · have offset := Nat.mul_le_mul_right ((S₀).copies.span n) (Nat.le_of_not_gt old)
      have cut := SourceCompletion.boundary_le_preKey I.wire f n normal i
      change k.val*((S₀).copies.span n) + (S₀).firstRounds n + 1 = j at eq
      change end₀ ≤ i.val*((S₀).copies.span n) + (S₀).firstRounds n at cut
      omega

private theorem advance_before (r : Tape S₀ n) (j : ℕ) (late : begin₀ ≤ j)
    (early : j < end₀) (p : Option (Row D₀)) :
    (proc₀ r).advance j p = OrderedSuffix.ordinary S₀ n D₀ R₀ r j p := by
  have pre := before_no_source I f n normal i late early
  have post := before_no_digest I f n normal i (j := j+1) (by omega) early
  have off := before_no_digest I f n normal i late early.le
  cases p with
  | none => rfl
  | some p =>
    change (emit D₀ j p).map _ = _
    rw [SourceAbort.emit_no_post (F := F) (W := W) S₀ n clock₀ active₀
      (physicalOps I f C n ops) (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites)) some j
      (by simp only [post,Option.any]) p, emitBefore,
      SourceAbort.capture_idle (F := F) (W := W) S₀ n clock₀ active₀
        (physicalOps I f C n ops) (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites)) some j
        (by simp only [pre,Option.any]) p, PMF.pure_bind]
    simp only [PMF.map_comp,Function.comp_def,OrderedSuffix.ordinary]
    apply congrArg (PMF.map · ((C.send j p.transcript p.control).run p.state))
    funext out
    rw [OwfCommit.FreshParent.keep_ordinary I f C n normal (physicalOps I f C n ops)
      (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites)) component r j off]
    cases out <;> rfl

private theorem interval_words (leaf : LeafPast I.wire f n normal i)
    (parent : FreshParent.Parents I.wire f n normal i)
    (left : List Message) (j : ℕ) (p : Option (Row D₀))
    (after : begin₀ ≤ j) (before : j+left.length ≤ end₀)
    (taken : ((words I.wire f n normal i leaf.1).drop (j-begin₀)).take left.length = left)
    (atClock : ∀ x, p = some x → x.transcript.length = j) :
    let r := tape I.wire f n normal i leaf parent
    PendingPrefix.suffix D₀ S₀ n R₀ choose₀ active₀ r j p left.length = drive D₀ R₀ n j left p := by
  dsimp only
  induction left generalizing j p with
  | nil => rfl
  | cons head tail ih =>
    let r := tape I.wire f n normal i leaf parent
    have early : j < end₀ := by simp only [List.length_cons] at before; omega
    obtain ⟨rest,eq,pref⟩ : ∃ rest, (words I.wire f n normal i leaf.1).drop (j-begin₀) = head::rest ∧
        rest.take tail.length = tail := by
      cases eq : (words I.wire f n normal i leaf.1).drop (j-begin₀) with
      | nil => simp [eq] at taken
      | cons first rest =>
        simp only [eq,List.length_cons,List.take_succ_cons,List.cons.injEq] at taken
        exact ⟨rest,congrArg (· :: rest) taken.1,taken.2⟩
    have current : (words I.wire f n normal i leaf.1)[j-begin₀]?.getD [] = head := by
      rw [← Nat.add_zero (j-begin₀), ← List.getElem?_drop, eq]
      rfl
    have one : (proc₀ r).advance j p = ParentCountingLaw.step D₀ R₀ n j head p := by
      rw [advance_before I f C n normal ops init base component i r j after early]
      cases p with
      | none => rfl
      | some p =>
        simp only [OrderedSuffix.ordinary,ParentCountingLaw.step]
        apply congrArg (PMF.map · ((C.send j p.transcript p.control).run p.state))
        funext out
        rcases out with _ | ⟨m,c,s⟩
        · rfl
        · dsimp only
          rw [reply_word I.wire f n normal i R₀ leaf parent p.transcript m
            (by rwa [atClock p rfl]) (by rwa [atClock p rfl]),atClock p rfl,current]
    have suffix_first (k : ℕ) :
        PendingPrefix.suffix D₀ S₀ n R₀ choose₀ active₀ r j p (k+1) =
          ((proc₀ r).advance j p).bind
            (fun q => PendingPrefix.suffix D₀ S₀ n R₀ choose₀ active₀ r (j+1) q k) := by
      induction k with
      | zero => simp [PendingPrefix.suffix,PMF.bind_pure]
      | succ k aux =>
        change (PendingPrefix.suffix D₀ S₀ n R₀ choose₀ active₀ r j p (k+1)).bind
          ((proc₀ r).advance (j+(k+1))) =
          ((proc₀ r).advance j p).bind (fun q =>
            (PendingPrefix.suffix D₀ S₀ n R₀ choose₀ active₀ r (j+1) q k).bind
              ((proc₀ r).advance (j+1+k)))
        rw [aux, PMF.bind_bind, show j+(k+1) = j+1+k by omega]
    rw [List.length_cons,suffix_first,one,drive]
    let μ := ParentCountingLaw.step D₀ R₀ n j head p
    apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
    refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
    apply congrArg (PMF.bindOnSupport μ)
    funext row seen
    apply ih (j+1) row (by omega) (by simp only [List.length_cons] at before; omega)
    · rw [show j+1-begin₀ = (j-begin₀)+1 by omega,← List.drop_drop,eq]
      exact pref
    · intro q eq
      rw [eq] at seen
      obtain ⟨x,back,len⟩ := OwfCommit.ParentCountingLaw.step_clock D₀ R₀ n j head seen
      rw [len,atClock x back]

/-- Actual guarded law at the beginning of the selected copy. Its unused
receiver bits are filled with a fixed value and are overwritten below. -/
def earlierLaw : PMF (Option (Row D₀)) :=
  (PMF.uniformOfFintype (EarlierCases I.wire f n i)).bind fun earlier =>
    (proc₀ (tape I.wire f n normal i ((fun _ => false),earlier) (blankParents I.wire f n normal i))).run begin₀

private theorem before_tape (leaf other : LeafPast I.wire f n normal i)
    (parent : FreshParent.Parents I.wire f n normal i) (same : leaf.2 = other.2) :
    (proc₀ (tape I.wire f n normal i leaf parent)).run begin₀ =
      (proc₀ (tape I.wire f n normal i other parent)).run begin₀ := by
  apply PendingPrefix.run_congr_before
  intro t early m
  let span := (S₀).copies.span n
  have before : t.length / span < i.val := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).2 early
  let j : Fin ((S₀).copies.count n) := ⟨t.length/span,before.trans i.isLt⟩
  let x := tape I.wire f n normal i leaf parent
  let y := tape I.wire f n normal i other parent
  have equal : (S₀).copies.receiverTape n x j = (S₀).copies.receiverTape n y j := by
    unfold x y tape
    rw [UnreadCoins.join_early _ _ _ _ _ _ _ ⟨j,before⟩,UnreadCoins.join_early _ _ _ _ _ _ _ ⟨j,before⟩]
    exact congrFun same ⟨j,before⟩
  have copy : (S₀).copies.replyCopy n x t m = (S₀).copies.replyCopy n y t m := by
    unfold SharedCommitment.Copies.replyCopy
    have bound : t.length / (S₀).copies.span n < (S₀).copies.count n := j.isLt
    simp only [dite_eq_left bound]
    change ((S₀).copies.selectedCode n j).reply ((S₀).copies.receiverTape n x j)
      ((S₀).copies.readCopy n t j) m =
      ((S₀).copies.selectedCode n j).reply ((S₀).copies.receiverTape n y j)
        ((S₀).copies.readCopy n t j) m
    rw [equal]
  change ((R₀).protocol (S₀).copies.protocol).reply n x t m =
    ((R₀).protocol (S₀).copies.protocol).reply n y t m
  simp only [PublicStop.Rule.protocol,SharedCommitment.Copies.protocol,copy]

private theorem fixed_before (leaf : LeafPast I.wire f n normal i)
    (parent : FreshParent.Parents I.wire f n normal i) :
    let r := tape I.wire f n normal i leaf parent
    (proc₀ r).run end₀ =
      ((proc₀ r).run begin₀).bind (drive D₀ R₀ n begin₀ (words I.wire f n normal i leaf.1)) := by
  dsimp only
  let r := tape I.wire f n normal i leaf parent
  let ws := words I.wire f n normal i leaf.1
  have len : ws.length = clock (jobs I.wire f n normal i) := ParentJobCoins.replies_length _ _
  have cut : end₀ = begin₀ + ws.length := by rw [len]; rfl
  have split := PendingPrefix.run_split D₀ S₀ n R₀ choose₀ active₀ r begin₀ ws.length
  rw [cut,split]
  apply OwfCommit.GuardedJobIH.bind_supported
  intro p seen
  apply interval_words I f C n normal ops init base component i leaf parent ws begin₀ p le_rfl (by rw [cut])
  · simp [ws]
  · intro q eq
    rw [eq] at seen
    exact (PendingPrefix.supported D₀ S₀ n R₀ choose₀ active₀ r begin₀ seen).1

/-- The measured pre-source row is produced by the real earlier-copy law,
then independent fresh triangular receiver rows for its native source jobs. -/
theorem before_freshJobs :
    HeavyCapturedCut.before I f C n normal ops init base component i (W := W) =
      (earlierLaw I f C n normal ops init base component i (W := W)).bind
        (freshJobs D₀ R₀ n (jobs I.wire f n normal i) begin₀) := by
  unfold HeavyCapturedCut.before earlierLaw
  rw [NativeTape.Reader.uniform_pair,PMF.bind_bind,PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (EarlierCases I.wire f n i)))
  funext earlier
  let parent := blankParents I.wire f n normal i
  let q := (proc₀ (tape I.wire f n normal i ((fun _ => false),earlier) parent)).run begin₀
  have point (coin : Bits (sourceWidth I.wire f n normal i)) :
      (proc₀ (tape I.wire f n normal i (coin,earlier) parent)).run end₀ =
        q.bind (drive D₀ R₀ n begin₀ (words I.wire f n normal i coin)) := by
    rw [fixed_before I f C n normal ops init base component i (coin,earlier) parent,
      before_tape I f C n normal ops init base component i (coin,earlier)
        ((fun _ => false),earlier) parent rfl]
  change ((PMF.uniformOfFintype (Bits (sourceWidth I.wire f n normal i))).bind fun coin =>
    (proc₀ (tape I.wire f n normal i (coin,earlier) parent)).run end₀) =
      q.bind (freshJobs D₀ R₀ n (jobs I.wire f n normal i) begin₀)
  simp_rw [point]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind q)
  funext p
  rw [← ParentCountingLaw.freshJobs_eq,← words_law I.wire f n normal i, PMF.bind_map]
  rfl

open CausalIH
open GuardedJobIH (wireState putMemory)

private theorem earlier_clock {p : Row D₀}
    (seen : some p ∈ (earlierLaw I f C n normal ops init base component i (W := W)).support) :
    p.transcript.length = begin₀ := by
  obtain ⟨earlier,_,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  exact (PendingPrefix.supported D₀ S₀ n R₀ choose₀ active₀
    (tape I.wire f n normal i ((fun _ => false),earlier) (blankParents I.wire f n normal i)) begin₀ live).1

private theorem drive_clock (j : ℕ) (ws : List Message) (p : Option (Row D₀))
    (atClock : ∀ r, p = some r → r.transcript.length = j) {q : Row D₀}
    (seen : some q ∈ (drive D₀ R₀ n j ws p).support) : q.transcript.length = j+ws.length := by
  induction ws generalizing j p with
  | nil =>
    rw [drive,PMF.mem_support_pure_iff] at seen
    simpa only [List.length_nil,Nat.add_zero] using atClock q seen.symm
  | cons word tail ih =>
    obtain ⟨r,live,done⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    have next (row : Row D₀) (eq : r = some row) : row.transcript.length = j+1 := by
      rw [eq] at live
      obtain ⟨old,back,len⟩ := OwfCommit.ParentCountingLaw.step_clock D₀ R₀ n j word live
      rw [len,atClock old back]
    rw [List.length_cons,show j+(tail.length+1) = j+1+tail.length by omega]
    exact ih (j+1) r next done

variable (prior later : Jobs) (id : ℕ) (N : NodeSpec)

/-- Execute only the earlier native source jobs. The selected receiver
rows have not been sampled at this point. -/
def prepare : PMF (Option (Row D₀)) :=
  (earlierLaw I f C n normal ops init base component i (W := W)).bind
    (freshJobs D₀ R₀ n prior begin₀)

local notation "prepare₀" => (prepare I f C n normal ops init base component i prior (W := W))

theorem prepare_clock {p : Row D₀} (seen : some p ∈ (prepare₀).support) :
    p.transcript.length = jobClock I.wire f n i prior := by
  unfold prepare at seen
  obtain ⟨p₀,live,done⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rw [← ParentCountingLaw.freshJobs_eq] at done
  obtain ⟨ws,law,run⟩ := (PMF.mem_support_bind_iff _ _ _).mp done
  have atClock (q : Row D₀) (eq : p₀ = some q) : q.transcript.length = begin₀ := by
    rw [eq] at live
    exact earlier_clock I f C n normal ops init base component i live
  rw [jobClock,← ParentJobCoins.wordLaw_length prior law]
  exact drive_clock I f C n normal ops init base component begin₀ ws p₀ atClock run

/-- Run the CHV-compatible causal sender on the protected native row,
keeping the actual selected IH transcript and the entire posterior row. -/
def visit : PMF (Option (PublicTranscript N.challenges N.outputWidth × Row D₀)) :=
  (prepare₀).bind fun
    | none => PMF.pure none
    | some p => ((wireSender C ((R₀).valid n) (jobClock I.wire f n i prior)).run
        N.challenges N.outputWidth 0 (wireState D₀ p)).map
        (Option.map fun x => (x.1,putMemory D₀ p.memory x.2))

local notation "visit₀" => (visit I f C n normal ops init base component i prior N (W := W))

/-- After the selected visit, consume the original remaining source jobs
before the physical recording. The selected transcript remains attached. -/
def completed : PMF (Option (PublicTranscript N.challenges N.outputWidth × Row D₀)) :=
  (visit₀).bind fun
    | none => PMF.pure none
    | some (τ,p) =>
      (freshJobs D₀ R₀ n later (jobClock I.wire f n i prior+N.rounds) (some p)).map
        (Option.map (τ,·))

private theorem freshJobs_abort (xs : Jobs) (j : ℕ) :
    freshJobs D₀ R₀ n xs j none = PMF.pure none := by
  induction xs generalizing j with
  | nil => rfl
  | cons head xs ih =>
    rcases head with ⟨id,M⟩
    rw [freshJobs,← ParentCountingLaw.freshRows_eq]
    simp only [OwfCommit.GuardedJobIH.drive_abort,PMF.pure_bind,ih,PMF.bind_const]
variable (partition : jobs I.wire f n normal i = prior ++ (id,N) :: later)
include partition

/-- This native prepare–visit–complete experiment projects exactly to the
pre-source row used by the measured pair. No conditioning on a live
prefix or a successful selected IH run enters the experiment. -/
theorem completed_row :
    (completed I f C n normal ops init base component i prior later N (W := W)).map
      (Option.map Prod.snd) =
      HeavyCapturedCut.before I f C n normal ops init base component i (W := W) := by
  let k := jobClock I.wire f n i prior + N.rounds
  rw [before_freshJobs I f C n normal ops init base component i,partition]
  change _ = (earlierLaw I f C n normal ops init base component i (W := W)).bind
    (freshJobs D₀ R₀ n (prior ++ (id,N) :: later) begin₀)
  rw [funext (ParentCountingLaw.at_job D₀ R₀ n prior later id N begin₀)]
  rw [← PMF.bind_bind]
  change (completed I f C n normal ops init base component i prior later N (W := W)).map
      (Option.map Prod.snd) = (prepare₀).bind fun p =>
        (freshRows D₀ R₀ n N.challenges N.outputWidth 0 (jobClock I.wire f n i prior) p).bind
          (freshJobs D₀ R₀ n later k)
  unfold completed visit
  simp only [PMF.map_bind, PMF.bind_bind]
  apply OwfCommit.GuardedJobIH.bind_supported
  intro p live
  rcases p with _ | p
  · simp only [PMF.pure_bind, PMF.pure_map,Option.map_none,← ParentCountingLaw.freshRows_eq,
      OwfCommit.GuardedJobIH.drive_abort,PMF.bind_const,freshJobs_abort I f C n normal ops init base component]
  · have time := prepare_clock I f C n normal ops init base component i prior live
    rw [job_sender_row I.wire f D₀ n normal i prior later id N partition p time]
    simp only [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨τ,s⟩
    · simpa only [Function.comp_apply,Option.map_none,PMF.pure_map] using
        (freshJobs_abort I f C n normal ops init base component (W := W) later k).symm
    · simp only [Function.comp_apply,Option.map_some,PMF.map_comp]
      change (freshJobs D₀ R₀ n later k (some (putMemory D₀ p.memory s))).map
        (Option.map Prod.snd ∘ Option.map (τ,·)) = _
      rw [show Option.map Prod.snd ∘ (Option.map (τ,·) : Option (Row D₀) → _) = _root_.id from
        funext (fun r => by cases r <;> rfl),PMF.map_id]

open private OwfCommit.TreeCandidates.slices OwfCommit.TreeCandidates.slices_append
  OwfCommit.TreeCandidates.slices_ids from OwfCommit.Recording.Coverage.TreeCandidates

omit partition
private theorem step_prefix (j : ℕ) (word : Message) {p : Option (Row D₀)} {q : Row D₀}
    (seen : some q ∈ (ParentCountingLaw.step D₀ R₀ n j word p).support) :
    ∃ x, p = some x ∧ x.transcript <+: q.transcript := by
  rcases p with _ | p
  · simp [ParentCountingLaw.step] at seen
  · obtain ⟨out,_,read⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases out with _ | ⟨m,c,s⟩
    · cases read
    · let r := if (R₀).valid n p.transcript && (R₀).senderOK n p.transcript m then word else []
      let t := p.transcript ++ [(m,r)]
      change (if (R₀).valid n t then some (⟨t,c,s,p.memory⟩ : Row D₀) else none) = some q at read
      split at read
      · obtain rfl := Option.some.inj read
        exact ⟨p,rfl,⟨_,rfl⟩⟩
      · contradiction

private theorem drive_prefix (j : ℕ) (ws : List Message) {p : Option (Row D₀)} {q : Row D₀}
    (seen : some q ∈ (drive D₀ R₀ n j ws p).support) :
    ∃ x, p = some x ∧ x.transcript <+: q.transcript := by
  induction ws generalizing j p with
  | nil =>
    rw [drive,PMF.mem_support_pure_iff] at seen
    exact ⟨q,seen.symm,⟨[],by simp⟩⟩
  | cons word tail ih =>
    obtain ⟨row,first,last⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨mid,rfl,tailPrefix⟩ := ih (j+1) last
    obtain ⟨input,back,initial⟩ := step_prefix I f C n normal ops init base component j word first
    exact ⟨input,back,initial.trans tailPrefix⟩

private theorem freshJobs_prefix (xs : Jobs) (j : ℕ) {p q : Row D₀}
    (seen : some q ∈ (freshJobs D₀ R₀ n xs j (some p)).support) :
    p.transcript <+: q.transcript := by
  rw [← ParentCountingLaw.freshJobs_eq] at seen
  obtain ⟨ws,_,run⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨x,read,extendsRun⟩ := drive_prefix I f C n normal ops init base component j ws run
  cases Option.some.inj read
  exact extendsRun

include partition
private theorem nodeWire_at_source {τ : PublicTranscript N.challenges N.outputWidth} (t : Transcript)
    (job : (t.drop (jobClock I.wire f n i prior)).take N.rounds = exchanges 0 τ) :
    TreeCandidates.nodeWire (shape I.wire f n normal i)
      (MaskCandidates.sourceWire I.wire f n normal i t) id = some (encodeFrom 0 τ) := by
  let sh := shape I.wire f n normal i
  let localWire := MaskCandidates.sourceWire I.wire f n normal i t
  let rem := later ++ firstParents sh
  have allJobs : firstSources sh ++ firstParents sh = prior ++ (id,N) :: rem := by
    change firstSources sh = prior ++ (id,N) :: later at partition
    rw [partition,List.append_assoc]
    rfl
  have fresh : id ∉ prior.map Prod.fst := by
    have h := jobs_nodup I.wire f n normal i
    rw [partition,List.map_append,List.nodup_append] at h
    intro present
    exact h.2.2 id present id (by simp) rfl
  have front : (OwfCommit.TreeCandidates.slices prior localWire).find?
      (fun pair => pair.1 == id) = none := by
    apply List.find?_eq_none.mpr
    intro x present
    have absent : x.1 ≠ id := by
      intro same
      apply fresh
      rw [← OwfCommit.TreeCandidates.slices_ids prior localWire]
      exact List.mem_map.mpr ⟨x,present,same⟩
    simp [absent]
  have cut : clock prior + N.rounds ≤ clock (firstSources sh) := by
    change firstSources sh = prior ++ (id,N) :: later at partition
    rw [partition,show clock (prior ++ (id,N) :: later) = clock prior + (N.rounds+clock later) by
      simp [clock]]
    omega
  have sourcePart : (localWire.drop (clock prior)).take N.rounds = exchanges 0 τ := by
    change (((t.drop begin₀).take (clock (firstSources sh))).drop (clock prior)).take N.rounds = _
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    exact job
  change ((OwfCommit.TreeCandidates.slices (firstSources sh ++ firstParents sh) localWire).find?
      (fun pair => pair.1 == id)).bind Prod.snd = _
  rw [allJobs,OwfCommit.TreeCandidates.slices_append,List.find?_append,front]
  simp only [OwfCommit.TreeCandidates.slices,beq_self_eq_true,List.find?_cons]
  rw [sourcePart,← expand_ih, TreeCandidates.compress_expand]
  rfl

/-- The selected IH transcript attached to the actual capture row is the
same protected transcript read from its original native job ID. -/
theorem completed_wire {τ : PublicTranscript N.challenges N.outputWidth} {q : Row D₀}
    (seen : some (τ,q) ∈ (completed I f C n normal ops init base component i prior later N (W := W)).support) :
    TreeCandidates.nodeWire (shape I.wire f n normal i)
      (MaskCandidates.sourceWire I.wire f n normal i q.transcript) id = some (encodeFrom 0 τ) := by
  obtain ⟨row,live,done⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  rcases row with _ | ⟨τ',p⟩
  · simp at done
  · obtain ⟨after,liveAfter,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp done
    rcases after with _ | q'
    · cases eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      have extendsVisit := freshJobs_prefix I f C n normal ops init base component _ _ liveAfter
      obtain ⟨input,prepared,accepted⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
      rcases input with _ | input
      · simp at accepted
      · obtain ⟨out,transmitted,read⟩ := (PMF.mem_support_map_iff _ _ _).mp accepted
        rcases out with _ | ⟨τ'',s⟩
        · cases read
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
          rw [wireSender_run,Nat.mul_zero,Nat.add_zero] at transmitted
          obtain ⟨coin,_,replayed⟩ := (PMF.mem_support_bind_iff _ _ _).mp transmitted
          have history := wireReplay_history C ((R₀).valid n) replayed
          have size := prepare_clock I f C n normal ops init base component i prior prepared
          obtain ⟨tail,extended⟩ := extendsVisit
          change s.1 ++ tail = q'.transcript at extended
          change s.1 = input.transcript ++ exchanges 0 τ'' at history
          rw [history] at extended
          apply nodeWire_at_source I f n normal i prior later id N partition
          rw [← extended,List.append_assoc,List.drop_append,size,Nat.sub_self,List.drop_zero,
            List.drop_eq_nil_iff.mpr size.le,List.nil_append]
          exact List.take_left' (exchanges_length 0 τ'')

open SampledWitness HonestOpening

/-- A checked reflected witness passes the IH equation of the selected
native visit, with its original seed, index and unpadded preimage. -/
theorem reflected_label (positive : 1 ≤ n) {τ : PublicTranscript N.challenges N.outputWidth}
    {p : Row D₀} (seen : some (τ,p) ∈
      (completed I f C n normal ops init base component i prior later N (W := W)).support)
    (site : ℕ) (scheduled : (jobs I.wire f n normal i)[site]? = some (id,N))
    (report : Report C (F.width n)) (valid : Valid I f C R₀ n i positive report)
    {maskPrefix : Transcript} {mask : Message}
    (retained : p.transcript <+: maskPrefix)
    (maskClock : maskPrefix.length = PreKeyExecution.boundary S₀ n i)
    (laterReport : ∃ key, (maskPrefix ++ [(mask,key)]) <+: report.transcript) :
    ∃ (z : Bits (ThresholdParameters.output n 0)) (x : Bits n)
      (index : Bits N.outputWidth) (seed : Bits N.seedWidth),
      HeavySourceContinuation.tagAt I f n i normal site report =
        some ⟨id,PermutationDecoder.binary (ThresholdParameters.output n 0) z,x⟩ ∧
      List.ofFn index = List.ofFn z ∧
      verifyWireLabel N.challenges N.outputWidth (encodeFrom 0 τ) (List.ofFn index)
        (List.ofFn seed ++ ((S₀).primitives n).nodeHash N.hashWidth (List.ofFn seed)
          (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) (f n x))) = true := by
  have before := (PMF.mem_support_map_iff _ _ _).mpr
    ⟨some (τ,p),seen,show Option.map Prod.snd (some (τ,p)) = some p from rfl⟩
  rw [completed_row I f C n normal ops init base component i prior later id N partition] at before
  unfold HeavyCapturedCut.before at before
  obtain ⟨leaf,_,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp before
  have atSource : p.transcript.length = end₀ :=
    (PendingPrefix.supported D₀ S₀ n R₀ choose₀ active₀
      (tape I.wire f n normal i leaf (blankParents I.wire f n normal i)) end₀ live).1
  have unchanged : MaskCandidates.sourceWire I.wire f n normal i maskPrefix =
      MaskCandidates.sourceWire I.wire f n normal i p.transcript := by
    obtain ⟨trail,rfl⟩ := retained
    exact MaskCandidates.protected_append I.wire f n normal i p.transcript trail atSource.ge
  obtain ⟨z,x,record,tag,index,checked,label,wire⟩ :=
    HeavySourceContinuation.tagAt_checked I f R₀ n i normal positive valid scheduled maskClock laterReport
  rw [unchanged,completed_wire I f C n normal ops init base component i prior later id N partition seen] at wire
  obtain ⟨a,h,same,_,checkedLabel⟩ := TreeCandidates.record_label ((S₀).primitives n)
    (TreeCandidates.lookup_native I.wire f n normal i) N record _ checked label
  refine ⟨z,x,a,h,tag,same.trans index,?_⟩
  rw [← Option.some.inj wire] at checkedLabel
  exact checkedLabel

omit partition

variable {contexts g b : ℕ}
  (cut : Fin contexts → Fin n) (context : PMF (Fin contexts))
  (fingerprint : NativeSourceInversion.Fingerprints (d n) b)
  (registers : Fin g ≃ Fin fingerprint.experiment.seeds) (θ : Fin contexts)

local notation "fit₀" => (Iff.mp (ProtocolGrid.normal_iff I.wire f n) normal)
local notation "node₀" => (TreeSourceExtraction.source (d := d n) cut fit₀ θ)
local notation "format₀" => (TreeSourceExtraction.format cut context (f n) fit₀ fingerprint registers)
local notation "binary₀" => (Equiv.symm (PermutationDecoder.binary (ThresholdParameters.output n 0)))

/-- The CHV predicate succeeds on the actual checked reflected word at
the selected site. The source seed is recovered from the protected label
at that very index, so the finite basis output need not save a second seed. -/
theorem reflected_accepts (positive : 1 ≤ n)
    (schedule : jobs I.wire f n normal i = prior ++ (id,node₀) :: later)
    {τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0)}
    {p : Row D₀} (seen : some (τ,p) ∈
      (completed I f C n normal ops init base component i prior later node₀ (W := W)).support)
    (site : ℕ) (scheduled : (jobs I.wire f n normal i)[site]? = some (id,node₀))
    (report : Report C (F.width n)) (valid : Valid I f C R₀ n i positive report)
    {maskPrefix : Transcript} {mask : Message}
    (retained : p.transcript <+: maskPrefix)
    (maskClock : maskPrefix.length = PreKeyExecution.boundary S₀ n i)
    (laterReport : ∃ key, (maskPrefix ++ [(mask,key)]) <+: report.transcript) :
    ∃ z : Fin (2 ^ ThresholdParameters.output n 0), ∃ x : Bits n,
      HeavySourceContinuation.tagAt I f n i normal site report = some ⟨id,z,x⟩ ∧
      NativeIHSource.checkSource format₀ θ binary₀ τ z
        ((format₀).labelSeed θ (NativeIHSource.lookupIndex binary₀ τ z)) (f n x) = true := by
  obtain ⟨z,x,index,h,tag,idx,checked⟩ :=
    reflected_label I f C n normal ops init base component i prior later id node₀ schedule positive
      seen site scheduled report valid retained maskClock laterReport
  let ind := PermutationDecoder.binary (ThresholdParameters.output n 0) z
  let h' : (format₀).Seed θ := h ∘ Fin.cast (TreeSourceExtraction.seedWidth_eq cut fit₀ θ)
  have sameSeed : h' ∘ Fin.cast (TreeSourceExtraction.seedWidth_eq cut fit₀ θ).symm = h := by
    funext j
    exact congrArg h (Fin.ext rfl)
  have pad : List.ofFn (SourceHiding.paddedImage (f n) x) =
      ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) (f n x) := by
    exact (List.ofFn_congr (ThresholdParameters.pad_width (Nat.le_max_right n (d n)) (f n x))
      (ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) (f n x)).get).symm.trans (List.ofFn_get _)
  have native := (node₀).label_wire (SourceHiding.paddedImage (f n) x) h
  have hash := (NativeTreeProtocol.nodePrimitives (fun _ => []) (fun _ _ => []) (fun _ _ => false)).hash
    node₀ h (SourceHiding.paddedImage (f n) x)
  change NativeTreeProtocol.nodeHash (node₀).hashWidth (List.ofFn h)
    (List.ofFn (SourceHiding.paddedImage (f n) x)) = _ at hash
  rw [pad,← ProtectedMiss.native_hash I f n i normal] at hash
  rw [hash, ← native, idx] at checked
  have opens : NativeIHSource.checkSource format₀ θ binary₀ τ ind h' (f n x) = true := by
    apply (TreeSourceExtraction.checkSource_wire cut context (f n) fit₀ fingerprint registers θ binary₀ τ ind h' x).mpr
    rw [sameSeed,Equiv.symm_apply_apply]
    exact checked
  have label : NativeIHSource.lookupIndex binary₀ τ ind = (format₀).label θ h' (f n x) :=
    of_decide_eq_true opens
  refine ⟨ind,x,tag,?_⟩
  rw [label, NativeIHSource.Format.labelSeed_label]
  exact opens

section Program

open NativeIHSource NativeIHLocalReplay

private def rowSender (j : ℕ) : Sender (Row D₀) where
  reply k p msg := ((wireSender C ((R₀).valid n) j).reply k (wireState D₀ p) msg).map
    (Option.map fun (word,s) => (word,putMemory D₀ p.memory s))

private theorem rowSender_run (j m k pos : ℕ) (p : Row D₀) :
    (rowSender I f C n normal ops init base component (W := W) j).run m k pos p =
      ((wireSender C ((R₀).valid n) j).run m k pos (wireState D₀ p)).map
      (Option.map fun (τ,s) => (τ,putMemory D₀ p.memory s)) := by
  induction m generalizing pos p with
  | zero => rw [Sender.run,Sender.run,PMF.pure_map]; rfl
  | succ m ih =>
    rw [Sender.run,Sender.run,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext row
    simp only [Sender.bit,rowSender,PMF.map_comp,PMF.map_bind]
    simp only [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨word,s⟩
    · simp [PMF.pure_map]
    · rcases word with _ | ⟨bit,_ | ⟨next,tail⟩⟩
      · simp [PMF.pure_map]
      · simp only [Function.comp_apply,Option.map_some]
        change PMF.map _ ((rowSender I f C n normal ops init base component (W := W) j).run m k
          (pos+1) (putMemory D₀ p.memory s)) = _
        rw [ih,PMF.map_comp,PMF.map_comp]
        apply congrArg (fun f => ((wireSender C ((R₀).valid n) j).run m k (pos+1) s).map f)
        funext result
        cases result <;> rfl
      · simp [PMF.pure_map]

/-- Attach the original coarse operations and measured posterior at the
completed native row. The selected IH transcript recovers the source seed. -/
def nativeReady (seedWidth : seeds = g) (indexWidth : indices = 2 ^ ThresholdParameters.output n 0)
    (fingerprintWidth : range = b) (site : Fin sites)
    (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
    (p : Row D₀) :
    Ready (sites := sites) (padded := padded) (d := C.memory) (estimates := estimates)
      (indices := 2 ^ ThresholdParameters.output n 0) format₀ θ := by
  subst g
  subst indices
  subst range
  let operations := ops i p.transcript p.control
  let F := TreeSourceExtraction.format cut context (f n) (Iff.mp (ProtocolGrid.normal_iff I.wire f n) normal)
    fingerprint registers
  exact {
    base := operations
    start := ⟨true,p.state⟩
    sourceSeed := fun j => F.labelSeed θ (lookupIndex binary₀ τ (operations.index site j)) }
/-- Assemble the native CHV prefix using the actual selected site.
`readReady` attaches the coarse circuit and initializes its working state
at the row reached by the original sender. -/
def program
    (readReady : (θ : Fin contexts) → Fin sites →
      PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0) → Row D₀ →
      Ready (sites := sites) (padded := padded) (d := C.memory) (estimates := estimates)
        (indices := 2 ^ ThresholdParameters.output n 0) format₀ θ) :
    Program (Fin contexts) (Row D₀) (d n) (TreeSourceExtraction.pivots n (d n))
      (ThresholdParameters.output n 0) T sites padded C.memory estimates g (2 ^ ThresholdParameters.output n 0) b where
  format := format₀
  index := binary₀
  prepare := fun _ c => prepare I f C n normal ops init base component i
    ((jobs I.wire f n normal i).take c.site.val) (W := W)
  sender := fun _ c => rowSender I f C n normal ops init base component (W := W)
    (jobClock I.wire f n i ((jobs I.wire f n normal i).take c.site.val))
  complete := fun θ c τ p =>
    (freshJobs D₀ R₀ n ((jobs I.wire f n normal i).drop (c.site.val+1))
      (jobClock I.wire f n i ((jobs I.wire f n normal i).take c.site.val) +
        (ThresholdParameters.sourceSpec (d n) (cut θ).val.succ (cut θ).isLt fit₀ false).rounds) (some p)).map
      (Option.map (readReady θ c.site τ))

set_option backward.isDefEq.respectTransparency false in
/-- The native CHV `prepareAt` and the protected recorder row are decoded
from the same execution. The full row is available before projecting to
the public CHV interface. -/
theorem prepareAt_eq
    (readReady : (θ : Fin contexts) → Fin sites →
      PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0) → Row D₀ →
      Ready (sites := sites) (padded := padded) (d := C.memory) (estimates := estimates)
        (indices := 2 ^ ThresholdParameters.output n 0) format₀ θ)
    (choice : Choice T sites padded) :
    let P := program I f C n normal ops init base component i cut context fingerprint registers readReady
    let js := jobs I.wire f n normal i
    prepareAt P θ choice =
      (completed I f C n normal ops init base component i
        (js.take choice.site.val) (js.drop (choice.site.val+1)) node₀ (W := W)).map
        (Option.map fun (τ,p) => ⟨θ,τ,readReady θ choice.site τ p⟩) := by
  dsimp only
  unfold prepareAt program completed visit
  simp only [PMF.map_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext input
  rcases input with _ | p
  · simp [PMF.pure_map]
  · dsimp only
    rw [rowSender_run, PMF.bind_map, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨τ,s⟩
    · simp [PMF.pure_map]
    · simp only [Function.comp_apply,Option.map_some,PMF.map_comp]
      apply congrArg (fun decode => (freshJobs D₀ R₀ n _ _ _).map decode)
      funext last
      cases last <;> rfl

/-- The CHV and physical checkpoints have a concrete common refinement.
The choice is fixed before the selected rows are generated. -/
theorem prepareAt_coupled
    (seedWidth : seeds = g) (indexWidth : indices = 2 ^ ThresholdParameters.output n 0) (fingerprintWidth : range = b)
    (choice : Choice T sites padded)
    (scheduled : (jobs I.wire f n normal i)[choice.site.val]? = some (id,node₀)) :
    let attach := fun θ => nativeReady I f C n normal ops init base component i cut context fingerprint registers θ
      (W := W) seedWidth indexWidth fingerprintWidth
    let P := program I f C n normal ops init base component i cut context fingerprint registers attach
    ∃ μ : PMF (Option (PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0) × Row D₀)),
      μ.map (Option.map Prod.snd) =
        HeavyCapturedCut.before I f C n normal ops init base component i (W := W) ∧
      μ.map (Option.map fun (τ,p) => ⟨θ,τ,attach θ choice.site τ p⟩) = prepareAt P θ choice := by
  dsimp only
  let js := jobs I.wire f n normal i
  let pre := js.take choice.site.val
  let tail := js.drop (choice.site.val+1)
  obtain ⟨within,job⟩ := List.getElem?_eq_some_iff.mp scheduled
  have partition : js = pre ++ (id,node₀) :: tail := by
    conv_lhs => rw [← List.take_append_drop choice.site.val js]
    change js.take choice.site.val ++ js.drop choice.site.val = pre ++ (id,node₀) :: tail
    rw [List.drop_eq_getElem_cons within,job]
  refine ⟨completed I f C n normal ops init base component i pre tail node₀ (W := W),
    completed_row I f C n normal ops init base component i pre tail id node₀ partition, ?_⟩
  symm
  exact prepareAt_eq I f C n normal ops init base component i cut context fingerprint registers θ _ choice

end Program

end Capture

end
end OwfCommit.SelectedSourceIH