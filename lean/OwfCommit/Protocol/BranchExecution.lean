import OwfCommit.Binding.Reduction.SenderPreKey
import OwfCommit.Binding.Reduction.SenderKey

/-! Force one scheduled receiver branch bit in the actual stopped sender
interaction. The digest and its posterior are generated before the bit is
answered. Matching branch-two observations carry their original fair weight. -/
namespace OwfCommit.BranchExecution

open TwoPhaseCommitment KeyInjection NativeSenderOpening SenderPreKey
open PrefixExecution ProverInstruments
open scoped Classical ENNReal
noncomputable section

variable (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n))

abbrev Coins := (Bits (A.setup n).keyWidth × Bits (A.treeReceiver n)) ×
  ({j : Fin (A.copies.count n) // j ≠ i} → Bits (A.copies.receiverWidth n))

def force (b : Bool) (z : Coins A n i) : Tape A n :=
  inject A n i z.1.1 ((b,z.1.2),z.2)

theorem force_read (b : Bool) (z : Coins A n i) :
    (A.setup n).key (A.copies.receiverTape n (force A n i b z) i) = z.1.1 ∧
    (A.setup n).branch (A.copies.receiverTape n (force A n i b z) i) = b ∧
    (A.setup n).receiverTreeTape (A.copies.receiverTape n (force A n i b z) i) = z.1.2 ∧
    ∀ j : {j : Fin (A.copies.count n) // j ≠ i}, A.copies.receiverTape n (force A n i b z) j.1 = z.2 j :=
  read_inject A n i _ _

/-- Isolate the exact receiver coin in a selected copy. -/
def coinLayout : Tape A n ≃ Bool × Coins A n i := (layout A n i).trans {
  toFun p := (p.2.1.1,(p.1,p.2.1.2),p.2.2)
  invFun p := (p.2.1.1,(p.1,p.2.1.2),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl }

@[simp] theorem force_is_layout (b : Bool) (z : Coins A n i) :
    (coinLayout A n i).symm (b,z) = force A n i b z := rfl

/-- Completed exchanges before the receiver can send the branch bit. At
this very exchange the sender produces its digest before seeing the reply. -/
def answerAt : ℕ := PreKeyExecution.boundary A n i + 1

variable (R : PublicStop.Rule)
private abbrev P := R.protocol A.copies.protocol

theorem reply_at_answer (normal : A.normal n = true) (tape : Tape A n)
    (pre localWire : Transcript) (offset : pre.length = i.val*A.copies.span n)
    (boundary : localWire.length = A.firstRounds n+1) (digest : Message) :
    (P A R).reply n tape (pre++localWire) digest =
      if R.valid n (pre++localWire) && R.senderOK n (pre++localWire) digest &&
          ((A.setup n).maskKey (r₁ := A.firstRounds n) localWire).isSome &&
          (digest.length == (A.setup n).outputWidth) then
        [(A.setup n).branch (A.copies.receiverTape n tape i)] else [] := by
  have inside : localWire.length < A.copies.span n := by
    change localWire.length < A.firstRounds n+3+A.secondRounds n+1
    omega
  simp only [P,PublicStop.Rule.protocol,
    A.copies.reply_at_copy n normal tape i pre localWire offset inside digest]
  by_cases live : (R.valid n (pre++localWire) && R.senderOK n (pre++localWire) digest) = true
  · simp only [live,ite_true,Bool.true_and]
    change (A.setup n).replyWire _ _ localWire digest = _
    have index : localWire.length - A.firstRounds n = 1 := by omega
    have late : ¬ localWire.length < A.firstRounds n := by omega
    simp [CopySetup.replyWire,late,index]
  · simp [Bool.eq_false_iff.mpr live]

theorem reply_before (normal : A.normal n = true) (z : Coins A n i) (b c : Bool)
    (t : Transcript) (early : t.length < answerAt A n i) (m : Message) :
    (P A R).reply n (force A n i b z) t m = (P A R).reply n (force A n i c z) t m := by
  have room : A.firstRounds n+1 < A.copies.span n := by
    change A.firstRounds n+1 < A.firstRounds n + 3 + A.secondRounds n + 1
    omega
  have spanPos : 0 < A.copies.span n := Nat.zero_lt_succ _
  let slot := t.length / A.copies.span n
  have earlierSlot : slot < i.val+1 := by
    apply (Nat.div_lt_iff_lt_mul spanPos).2
    rw [Nat.succ_mul]
    unfold answerAt PreKeyExecution.boundary at early
    omega
  let j : Fin (A.copies.count n) := ⟨slot,earlierSlot.trans_le i.isLt⟩
  let pre := t.take (j.val * A.copies.span n)
  let localWire := t.drop (j.val * A.copies.span n)
  have cut : j.val * A.copies.span n ≤ t.length := Nat.div_mul_le_self _ _
  have prefixLength : pre.length = j.val*A.copies.span n := by
    rw [List.length_take, Nat.min_eq_left cut]
  have suffixLength : localWire.length = t.length % A.copies.span n := by
    rw [List.length_drop]
    have rem := Nat.mod_add_div t.length (A.copies.span n)
    rw [Nat.mul_comm] at rem
    change t.length % A.copies.span n + j.val*A.copies.span n = t.length at rem
    omega
  have split : pre ++ localWire = t := List.take_append_drop _ _
  have inside : localWire.length < A.copies.span n := suffixLength ▸ Nat.mod_lt _ spanPos
  rw [← split]
  simp only [P,PublicStop.Rule.protocol,A.copies.reply_at_copy n normal _ j pre localWire prefixLength inside m]
  by_cases same : j = i
  · have offset : pre.length = i.val*A.copies.span n := by simpa only [same] using prefixLength
    have before : localWire.length ≤ A.firstRounds n := by
      rw [← split,List.length_append,offset,answerAt,PreKeyExecution.boundary] at early
      omega
    rw [same]
    congr 1
    change (A.setup n).replyWire _ _ localWire m = (A.setup n).replyWire _ _ localWire m
    by_cases strict : localWire.length < A.firstRounds n
    · simp only [CopySetup.replyWire,strict,ite_true,(force_read A n i b z).2.2.1,(force_read A n i c z).2.2.1]
    · have atKey : localWire.length = A.firstRounds n := by omega
      simp [CopySetup.replyWire,atKey,(force_read A n i b z).1,(force_read A n i c z).1]
  · rw [(force_read A n i b z).2.2.2 ⟨j,same⟩,(force_read A n i c z).2.2.2 ⟨j,same⟩]

section Circuit
variable (C : Circuit)

abbrev PositionAt := Position C (P A R) n
private abbrev on (b : Bool) (z : Coins A n i) :=
  onTape C (P A R) n (R.valid n) (force A n i b z)

/-- The complete live posterior and public prefix have the same law under
either forced bit before the answer. Stopped executions remain in the law. -/
theorem prefix_before (normal : A.normal n = true) (z : Coins A n i) (b c : Bool) (k : ℕ)
    (early : k ≤ answerAt A n i) :
    (((on A n i R C b z).run k).map (observe C (P A R) n)) =
      (((on A n i R C c z).run k).map (observe C (P A R) n)) := by
  have first := observe_onTape C (P A R) n (R.valid n) rfl (force A n i b z) k
  have second := observe_onTape C (P A R) n (R.valid n) rfl (force A n i c z) k
  have same := (machine C).run_congr_before (R.valid n) ((P A R).reply n (force A n i b z))
    ((P A R).reply n (force A n i c z)) k
    (fun t h m => reply_before A n i R normal z b c t (h.trans_le early) m)
  exact first.trans ((congrArg (PMF.map (observeSnapshot C (R.valid n))) same).trans second.symm)

abbrev Digest := Transcript × Message × Private C

private def emit : Option (Transcript × Private C) → PMF (Option (Digest C))
  | none => PMF.pure none
  | some (t,state) => ((C.send (answerAt A n i) t state.1).run state.2).map fun o =>
    o.map fun out => (t,out.1,out.2)

/-- The digest on the sender wire and the post-emission private state,
before the same exchange's receiver answer. `none` is the original abort. -/
def preAnswer (b : Bool) (z : Coins A n i) : PMF (Option (Digest C)) :=
  (((on A n i R C b z).run (answerAt A n i)).map (observe C (P A R) n)).bind (emit A n i C)

theorem preAnswer_independent (normal : A.normal n = true) (z : Coins A n i) (b c : Bool) :
    preAnswer A n i R C b z = preAnswer A n i R C c z := by
  unfold preAnswer
  rw [prefix_before A n i R C normal z b c _ le_rfl]

def forcedRun (b : Bool) : PMF (Option (PositionAt A n R C)) :=
  (PMF.uniformOfFintype (Coins A n i)).bind fun z => (on A n i R C b z).run ((P A R).rounds n)

theorem fair_run : run C (P A R) n (R.valid n) =
    (PMF.uniformOfFintype Bool).bind (forcedRun A n i R C) := by
  rw [run,run_mixture]
  change ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
    (onTape C (P A R) n (R.valid n) tape).run ((P A R).rounds n)) = _
  rw [← PermutationDecoder.map_uniform (coinLayout A n i).symm,PMF.bind_map,
    NativeTape.Reader.uniform_pair,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def,force_is_layout]
  rfl

private theorem digest_packet {H : HonestOpening.Primitives} {input r₁ : ℕ} (S : CopySetup H input)
    {t : Transcript} {head : CopySetup.Header input S.keyWidth}
    (parsed : S.parseHeader (r₁ := r₁) t = some head) :
    t[r₁+1]? = some (head.hash,[head.second]) := by
  unfold CopySetup.parseHeader at parsed
  split at parsed
  · rename_i m k y b tail eq
    cases hm : InteractiveHashing.decodeBits (input+1) m with
    | none => simp [hm] at parsed
    | some mask =>
      cases hk : InteractiveHashing.decodeBits S.keyWidth k with
      | none => simp [hm,hk] at parsed
      | some key =>
        by_cases size : y.length = S.outputWidth
        · simp [hm,hk,size] at parsed
          subst head
          rw [← List.getElem?_drop (xs := t) (i := r₁)]
          simp [eq]
        · simp [hm,hk,size] at parsed
  · contradiction

/-- A parsed header on a reached row reports the actual tape coin. Wire
`true` denotes branch two. An aborted run has no such terminal row. -/
theorem header_branch_of_replies (normal : A.normal n = true) {p : PositionAt A n R C}
    (answered : SenderKey.Answered (P A R) n p.tape p.transcript)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) = some head) :
    head.second = (A.setup n).branch (A.copies.receiverTape n p.tape i) := by
  let off := i.val*A.copies.span n
  let atLocal := A.firstRounds n+1
  have fit : atLocal < A.copies.span n := by
    change A.firstRounds n+1 < A.firstRounds n+3+A.secondRounds n+1
    omega
  have packet := digest_packet (A.setup n) parsed
  change ((p.transcript.drop off).take (A.copies.span n))[atLocal]? = _ at packet
  rw [List.getElem?_take,ite_eq_left fit,List.getElem?_drop] at packet
  obtain ⟨inside,elem⟩ := List.getElem?_eq_some_iff.mp packet
  have actual := answered (off+atLocal) inside
  rw [elem,List.take_add] at actual
  let pre := p.transcript.take off
  let localWire := (p.transcript.drop off).take atLocal
  have lo : pre.length = off := by simp [pre,Nat.min_eq_left (show off ≤ p.transcript.length by omega)]
  have size : localWire.length = atLocal := by
    simp [localWire,Nat.min_eq_left (show atLocal ≤ p.transcript.length-off by omega)]
  change [head.second] = (P A R).reply n p.tape (pre++localWire) head.hash at actual
  rw [reply_at_answer A n i R normal p.tape pre localWire lo size] at actual
  split at actual
  · exact (List.cons.inj actual).1
  · contradiction

theorem header_branch (normal : A.normal n = true) {j : ℕ} {p : PositionAt A n R C}
    (reached : Reached C (P A R) n (R.valid n) j p)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) = some head) :
    head.second = (A.setup n).branch (A.copies.receiverTape n p.tape i) :=
  header_branch_of_replies A n i R C normal (SenderKey.receiver_reply _ _ _ _ reached) parsed

theorem onTape_read (tape : Tape A n) (j : ℕ) {p : PositionAt A n R C}
    (supported : some p ∈ ((onTape C (P A R) n (R.valid n) tape).run j).support) :
    p.tape = tape := by
  induction j generalizing p with
  | zero =>
    change some p ∈ ((PMF.pure (start C (P A R) n tape)).map some).support at supported
    rw [PMF.pure_map,PMF.mem_support_pure_iff] at supported
    obtain rfl := Option.some.inj supported
    rfl
  | succ j ih =>
    obtain ⟨prior,priorSupported,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
    rcases prior with _ | q
    · simp [Process.advance] at next
    · change some p ∈ (((C.send j q.transcript q.control).run q.state).map
        (NativeSenderOpening.reply C (P A R) n (R.valid n) q)).support at next
      obtain ⟨result,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp next
      rcases result with _ | ⟨m,c,ρ⟩
      · cases eq
      · by_cases live : R.valid n (exchange C (P A R) n q m) = true
        · have position : (⟨q.tape,exchange C (P A R) n q m,c,ρ⟩ : PositionAt A n R C) = p :=
            Option.some.inj (by simpa only [NativeSenderOpening.reply,live,ite_true] using eq)
          have previous : q.tape = tape := ih (p := q) priorSupported
          rw [← position]
          exact previous
        · simp [NativeSenderOpening.reply,live] at eq

theorem forced_header (normal : A.normal n = true) (b : Bool) {p : PositionAt A n R C}
    (supported : some p ∈ (forcedRun A n i R C b).support)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) = some head) :
    head.second = b := by
  have fair : some p ∈ (run C (P A R) n (R.valid n)).support := by
    rw [fair_run A n i R C]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨b,by simp,supported⟩
  have reached := (reached_iff_support C (P A R) n (R.valid n) _ p).mpr fair
  obtain ⟨z,_,row⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
  have tape := onTape_read A n R C (force A n i b z) _ row
  have actual := header_branch A n i R C normal reached parsed
  rw [tape,(force_read A n i b z).2.1] at actual
  exact actual

/-- Retain only parsed branch-two positions and read their outcome. Other
positions, including a public stop, remain failures in the same law. -/
def selectSecond {X : Type} (read : PositionAt A n R C → X) : Option (PositionAt A n R C) → Option X
  | none => none
  | some p => do
      let head ← (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i)
      if head.second then some (read p) else none

private theorem forcedFalse_second {X : Type} (normal : A.normal n = true) (read : PositionAt A n R C → X) :
    (forcedRun A n i R C false).map (selectSecond A n i R C read) = PMF.pure none := by
  let μ := forcedRun A n i R C false
  have skip : ∀ p ∈ μ.support, selectSecond A n i R C read p = none := by
    rintro (_ | p) supported
    · rfl
    · cases parsed : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) with
      | none => simp [selectSecond,parsed]
      | some head => simp [selectSecond,parsed,forced_header A n i R C normal false supported parsed]
  rw [← PMF.bind_pure_comp]
  change μ.bind (fun p => PMF.pure (selectSecond A n i R C read p)) = _
  rw [← PMF.bindOnSupport_eq_bind]
  have no := PMF.bindOnSupport_eq_bind μ (fun _ => PMF.pure (none : Option X))
  refine (congrArg (PMF.bindOnSupport μ) ?_).trans (no.trans (PMF.bind_const _ _))
  funext p supported
  rw [skip p supported]

theorem fair_second_law {X : Type} (normal : A.normal n = true) (read : PositionAt A n R C → X) :
    (run C (P A R) n (R.valid n)).map (selectSecond A n i R C read) =
      (PMF.uniformOfFintype Bool).bind (fun b => if b then
        (forcedRun A n i R C true).map (selectSecond A n i R C read) else PMF.pure none) := by
  rw [fair_run A n i R C,PMF.map_bind]
  congr 1
  funext b
  cases b
  · exact forcedFalse_second A n i R C normal read
  · rfl

theorem fair_second_some {X : Type} (normal : A.normal n = true) (read : PositionAt A n R C → X) (x : X) :
    ((run C (P A R) n (R.valid n)).map (selectSecond A n i R C read)) (some x) =
      (1/2 : ℝ≥0∞) * ((forcedRun A n i R C true).map (selectSecond A n i R C read)) (some x) := by
  rw [fair_second_law A n i R C normal,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply,one_div]

theorem fair_second_none {X : Type} (normal : A.normal n = true) (read : PositionAt A n R C → X) :
    ((run C (P A R) n (R.valid n)).map (selectSecond A n i R C read)) none =
      (1/2 : ℝ≥0∞) * ((forcedRun A n i R C true).map (selectSecond A n i R C read)) none + 1/2 := by
  rw [fair_second_law A n i R C normal,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply,one_div]

theorem fair_second_score {X : Type} [Fintype X] (normal : A.normal n = true)
    (read : PositionAt A n R C → X) (score : X → ℝ) :
    (∑ x, (((run C (P A R) n (R.valid n)).map (selectSecond A n i R C read)) (some x)).toReal * score x) =
      (1/2 : ℝ) * ∑ x, (((forcedRun A n i R C true).map (selectSecond A n i R C read)) (some x)).toReal * score x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [fair_second_some A n i R C normal read,ENNReal.toReal_mul,mul_assoc]
  norm_num

/-- A stochastic continuation may use the physical posterior of the terminal
position. An atom absent from every supported forced-first row receives its
original half weight from the forced-second run. -/
theorem fair_bind_of_zero_first {X : Type} (q : Option (PositionAt A n R C) → PMF X) (x : X)
    (zero : ∀ o ∈ (forcedRun A n i R C false).support, q o x = 0) :
    ((run C (P A R) n (R.valid n)).bind q) x =
      (1/2 : ℝ≥0∞) * ((forcedRun A n i R C true).bind q) x := by
  let μ := forcedRun A n i R C false
  have never : (μ.bind q) x = 0 := by
    rw [PMF.bind_apply]
    have point (o : Option (PositionAt A n R C)) : μ o * q o x = 0 := by
      by_cases supported : o ∈ μ.support
      · exact mul_eq_zero.mpr (Or.inr (zero o supported))
      · exact mul_eq_zero.mpr (Or.inl (not_ne_iff.mp fun nz => supported ((PMF.mem_support_iff _ _).mpr nz)))
    simp_rw [point,tsum_zero]
  rw [fair_run A n i R C,PMF.bind_bind,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  change PMF.uniformOfFintype Bool true * ((forcedRun A n i R C true).bind q) x +
    PMF.uniformOfFintype Bool false * (μ.bind q) x = _
  rw [never]
  simp [PMF.uniformOfFintype_apply,one_div]

theorem fair_second_bind {X : Type} (normal : A.normal n = true)
    (q : Option (PositionAt A n R C) → PMF (Option X)) (x : X)
    (abort : q none = PMF.pure none)
    (onlySecond : ∀ p, some p ∈ (forcedRun A n i R C false).support → q (some p) (some x) ≠ 0 →
      ∃ head, (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) =
        some head ∧ head.second = true) :
    ((run C (P A R) n (R.valid n)).bind q) (some x) =
      (1/2 : ℝ≥0∞) * ((forcedRun A n i R C true).bind q) (some x) := by
  apply fair_bind_of_zero_first A n i R C q (some x)
  rintro (_ | p) supported
  · simp [abort]
  · by_contra hit
    obtain ⟨head,parsed,second⟩ := onlySecond p supported hit
    have first := forced_header A n i R C normal false supported parsed
    rw [first] at second
    contradiction

private def answer (tape : Tape A n) : Option (Digest C) → Option (PositionAt A n R C)
  | none => none
  | some (t,m,c,ρ) => NativeSenderOpening.reply C (P A R) n (R.valid n) ⟨tape,t,c,ρ⟩ (some (m,c,ρ))

private theorem next_run (b : Bool) (z : Coins A n i) :
    (on A n i R C b z).run (answerAt A n i+1) =
      (preAnswer A n i R C b z).map (answer A n R C (force A n i b z)) := by
  simp only [Process.run,preAnswer,PMF.map_bind,PMF.bind_map,Function.comp_def]
  let μ := (on A n i R C b z).run (answerAt A n i)
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext o supported
  rcases o with _ | p
  · simp [Process.advance,observe,emit,answer,PMF.pure_map]
  · have tape := onTape_read A n R C (force A n i b z) _ supported
    change ((C.send (answerAt A n i) p.transcript p.control).run p.state).map
      (NativeSenderOpening.reply C (P A R) n (R.valid n) p) = _
    simp only [observe,emit,PMF.map_comp,Function.comp_def]
    congr 1
    funext result
    rcases result with _ | ⟨m,c,ρ⟩
    · rfl
    · simp [answer,NativeSenderOpening.reply,exchange,tape]
      rfl

private def tail {X : Type} (F : Process X) (j : ℕ) : ℕ → Option X → PMF (Option X)
  | 0, o => PMF.pure o
  | k+1, o => (tail F j k o).bind (F.advance (j+k))

private theorem cut_run {X : Type} (F : Process X) (j k : ℕ) :
    F.run (j+k) = (F.run j).bind (tail F j k) := by
  induction k with
  | zero => simp [tail,PMF.bind_pure]
  | succ k ih =>
    change F.run ((j+k)+1) = (F.run j).bind (tail F j (k+1))
    simp only [Process.run,tail,ih,PMF.bind_bind]

private theorem answer_finishes (normal : A.normal n = true) :
    answerAt A n i+1 ≤ (P A R).rounds n := by
  have fit : A.firstRounds n+2 ≤ A.copies.span n := by
    change A.firstRounds n+2 ≤ A.firstRounds n+3+A.secondRounds n+1
    omega
  have localBound : answerAt A n i+1 ≤ (i.val+1)*A.copies.span n := by
    rw [answerAt,PreKeyExecution.boundary,Nat.succ_mul]
    omega
  change _ ≤ if A.normal n then A.copies.count n*A.copies.span n else 1
  simp only [normal,ite_true]
  exact localBound.trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt))

/-- Resume the same sender from the emitted digest, using the forced
receiver answer and then the original instruments for every later exchange. -/
def afterAnswer (b : Bool) (z : Coins A n i) (emitted : Option (Digest C)) :
    PMF (Option (PositionAt A n R C)) :=
  tail (on A n i R C b z) (answerAt A n i+1) ((P A R).rounds n-(answerAt A n i+1))
    (answer A n R C (force A n i b z) emitted)

theorem forced_from_preAnswer (normal : A.normal n = true) (b : Bool) :
    forcedRun A n i R C b = (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
      (preAnswer A n i R C false z).bind (afterAnswer A n i R C b z) := by
  unfold forcedRun
  congr 1
  funext z
  have eq := cut_run (on A n i R C b z) (answerAt A n i+1) ((P A R).rounds n-(answerAt A n i+1))
  rw [Nat.add_sub_of_le (answer_finishes A n i R normal),next_run A n i R C b z,
    preAnswer_independent A n i R C normal z b false,PMF.bind_map] at eq
  exact eq

/-- The fair bit can be drawn after sampling the common digest and posterior
and before either continuation. Failure is carried by the same PMF. -/
theorem fair_from_preAnswer (normal : A.normal n = true) :
    run C (P A R) n (R.valid n) = (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
      (preAnswer A n i R C false z).bind fun emitted =>
        (PMF.uniformOfFintype Bool).bind fun b => afterAnswer A n i R C b z emitted := by
  rw [fair_run A n i R C]
  change ((PMF.uniformOfFintype Bool).bind fun b => forcedRun A n i R C b) = _
  simp_rw [forced_from_preAnswer A n i R C normal]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype (Coins A n i))]
  congr 1
  funext z
  exact PMF.bind_comm _ _ _

/-- At fixed remaining coins, even the complete pre-answer posterior is
independent of the branch bit. The abort outcome is included. -/
theorem preAnswer_coin_independent (normal : A.normal n = true) (z : Coins A n i) :
    ((PMF.uniformOfFintype Bool).bind fun b => (preAnswer A n i R C b z).map fun o => (o,b)) =
      (preAnswer A n i R C false z).bind fun o => (PMF.uniformOfFintype Bool).map fun b => (o,b) := by
  calc
    _ = (PMF.uniformOfFintype Bool).bind (fun b => (preAnswer A n i R C false z).map fun o => (o,b)) := by
      congr 1
      funext b
      rw [preAnswer_independent A n i R C normal z b false]
    _ = _ := by
      simp only [← PMF.bind_pure_comp,Function.comp_def]
      exact PMF.bind_comm _ _ _

private theorem check_coin (want keep : Bool) (outcome : Bool → PMF Bool) :
    (((PMF.uniformOfFintype Bool).bind fun b => if (b == want) && keep then outcome b else PMF.pure false)
      true) = if keep then (1/2 : ℝ≥0∞)*outcome want true else 0 := by
  rw [PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  cases want <;> cases keep <;> simp [PMF.uniformOfFintype_apply,one_div]

private theorem bind_scaled_le {X : Type} (μ : PMF X) (L H : X → PMF Bool) (s : ℝ≥0∞)
    (bounds : ∀ x, L x true ≤ s * H x true) : (μ.bind L) true ≤ s * (μ.bind H) true := by
  rw [PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  have bound := bounds x
  calc
    _ ≤ μ x * (s*H x true) := by gcongr
    _ = _ := by ac_rfl

/-- A selected stop/continue event filters the actual pre-answer digest
and then the actual terminal outcome. Aborts on either side fail. -/
def branchEvent (want : Bool) (keep : Digest C → Bool) (accept : PositionAt A n R C → Bool) : PMF Bool :=
  (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
    (preAnswer A n i R C false z).bind fun emitted =>
      (PMF.uniformOfFintype Bool).bind fun b =>
        if (b == want) && emitted.any keep then
          (afterAnswer A n i R C b z emitted).map (fun o => o.any accept)
        else PMF.pure false

/-- Reaching a prescribed coin and terminal event costs at most half the
original mass allowed by the pre-answer predicate. -/
theorem branchEvent_le_half (want : Bool) (keep : Digest C → Bool) (accept : PositionAt A n R C → Bool) :
    (branchEvent A n i R C want keep accept) true ≤ (1/2 : ℝ≥0∞) *
      (((PMF.uniformOfFintype (Coins A n i)).bind fun z =>
        (preAnswer A n i R C false z).map (fun o => o.any keep)) true) := by
  unfold branchEvent
  apply bind_scaled_le
  intro z
  rw [← PMF.bind_pure_comp]
  apply bind_scaled_le
  intro o
  rw [check_coin]
  cases yes : o.any keep
  · simp [yes]
  · simp only [yes,ite_true,Function.comp_apply,PMF.pure_apply_self]
    gcongr
    exact PMF.coe_le_one _ _

theorem branchEvent_le_half_reached (want : Bool) (keep : Digest C → Bool) (accept : PositionAt A n R C → Bool) :
    (branchEvent A n i R C want keep accept) true ≤ (1/2 : ℝ≥0∞) := by
  refine (branchEvent_le_half A n i R C want keep accept).trans ?_
  conv_rhs => rw [← mul_one (1/2 : ℝ≥0∞)]
  gcongr
  exact PMF.coe_le_one _ _

end Circuit

end
end OwfCommit.BranchExecution
