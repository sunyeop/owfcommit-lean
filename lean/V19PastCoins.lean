import V19NativeTrial
import V19SelectedOpening

/-! Receiver coins consumed before the mask do not affect any later native reply.
The subsequent interaction retains the transcript, sender control and state. -/
namespace OwfCommit.V19PastCoins

open NativeHonestTree NativeTape.Reader TwoPhaseCommitment ClassicalInteraction
open V19Parameters V19Grid V19BranchExecution V19KeyInjection V19PrivateStopping
open NativeSenderOpening ProverInstruments
noncomputable section

def agreeFrom {r : ℕ} (k : ℕ) (x y : Bits r) : Prop := ∀ j : Fin r, k ≤ j.val → x j = y j

private def width₁ (s : Shape) := (table (firstSources s ++ firstParents s)).width

private def SecondOnly {H input a b s r : _} (k : ℕ) (T : TreeCode H input a b s r) : Prop :=
  ∀ x y : Bits r, agreeFrom k x y → ∀ first t m, T.secondReply x first t m = T.secondReply y first t m

private theorem changeRounds {H input a b a' b' s r : _} (k : ℕ) (ha : a = a') (hb : b = b')
    (T : TreeCode H input a b s r) (ok : SecondOnly k T) :
    SecondOnly k (ha ▸ hb ▸ T : TreeCode H input a' b' s r) := by
  cases ha
  cases hb
  exact ok

private theorem normal_second {n d pred : ℕ} (f : Bits n → Bits d) (h : output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : Grid n (pred+1)) :
    SecondOnly (width₁ (tree d θ h (Nat.zero_lt_succ _))) (normalCode f h target mask θ) := by
  unfold normalCode
  apply changeRounds
  intro x y agree first t m
  let shape := tree d θ h (Nat.zero_lt_succ _)
  let u := table (firstSources shape ++ firstParents shape)
  let v := table (secondOrder shape)
  let fits := (clock_width_agreement (d := d) θ (firstVariant h) h (Nat.zero_lt_succ _)).2.2.le
  have same : (splitTape u.width v.width (prefixBits fits x)).2 =
      (splitTape u.width v.width (prefixBits fits y)).2 := by
    funext j
    exact agree _ (by change u.width ≤ u.width+j.val; omega)
  change fixedReply (repliesTo (v.read ((splitTape u.width v.width (prefixBits fits x)).2)) (secondOrder shape)) t m = _
  change _ = fixedReply (repliesTo (v.read ((splitTape u.width v.width (prefixBits fits y)).2)) (secondOrder shape)) t m
  rw [same]

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (schedule K f).normal n = true)
private abbrev A := schedule K f
private abbrev fit := (normal_iff K f n).mp normal

abbrev firstWidth (i : Fin ((A K f).copies.count n)) :=
  width₁ (V19Abort.shapeAt K f n (fit K f n normal) ((A K f).copies.pair n i).1)

private theorem selected_second (i : Fin ((A K f).copies.count n)) :
    SecondOnly (firstWidth K f n normal i)
      ((A K f).tree n ((A K f).copies.pair n i).1 ((A K f).copies.pair n i).2) :=
  threshold_induction K f n (fit K f n normal) _ _
    (fun θ {_ _ _ _ _ _} T => SecondOnly (width₁ (tree (d n) θ (fit K f n normal) (Nat.zero_lt_succ _))) T)
    (normal_second (f n) (fit K f n normal) (K.target n) V19Mask.bitHash)

private theorem reply_after {H input a b s r : _} (T : TreeCode H input a b s r) (S : CopySetup H input)
    {k : ℕ} (code : SecondOnly k T) (x y : Bits (S.receiverCoins r))
    (key : S.key x = S.key y) (branch : S.branch x = S.branch y)
    (same : agreeFrom k (S.receiverTreeTape x) (S.receiverTreeTape y))
    (t : Transcript) (m : Message) (afterFirst : a ≤ t.length) :
    S.replyWire T x t m = S.replyWire T y t m := by
  have second := code _ _ same
  simp only [CopySetup.replyWire,ite_eq_right (Nat.not_lt_of_ge afterFirst),key,branch]
  cases t.length - a with
  | zero => rfl
  | succ z =>
    cases z with
    | zero => rfl
    | succ z =>
      cases z with
      | zero => rfl
      | succ z => simp only [second]

/-- The key, forced branch, selected second-phase coins and every later
copy suffice for all future replies. The old receiver coins are unrestricted. -/
structure SameFuture (i : Fin ((A K f).copies.count n)) (x y : Tape (A K f) n) : Prop where
  key : ((A K f).setup n).key ((A K f).copies.receiverTape n x i) =
    ((A K f).setup n).key ((A K f).copies.receiverTape n y i)
  branch : ((A K f).setup n).branch ((A K f).copies.receiverTape n x i) =
    ((A K f).setup n).branch ((A K f).copies.receiverTape n y i)
  second : agreeFrom (firstWidth K f n normal i)
    (((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n x i))
    (((A K f).setup n).receiverTreeTape ((A K f).copies.receiverTape n y i))
  later : ∀ j : Fin ((A K f).copies.count n), i.val < j.val →
    (A K f).copies.receiverTape n x j = (A K f).copies.receiverTape n y j

variable (R : PublicStop.Rule) (i : Fin ((A K f).copies.count n)) (x y : Tape (A K f) n)
private abbrev boundary := V19PreKeyExecution.boundary (A K f) n i
private abbrev P := R.protocol (A K f).copies.protocol

theorem reply_eq (same : SameFuture K f n normal i x y) (t : Transcript) (m : Message)
    (after : boundary K f n i ≤ t.length) :
    (P K f R).reply n x t m = (P K f R).reply n y t m := by
  have native : (A K f).copies.replyCopy n x t m = (A K f).copies.replyCopy n y t m := by
    let copies := (A K f).copies
    let span := copies.span n
    have spanpos : 0 < span := Nat.succ_pos _
    have start : i.val*span ≤ t.length := Nat.le_trans (Nat.le_add_right _ _) after
    have le : i.val ≤ t.length / span := (Nat.le_div_iff_mul_le spanpos).mpr start
    unfold SharedCommitment.Copies.replyCopy
    by_cases bound : t.length / (A K f).copies.span n < (A K f).copies.count n
    · simp only [dite_eq_left bound]
      let j : Fin (copies.count n) := ⟨t.length/span,bound⟩
      change (copies.selectedCode n j).reply (copies.receiverTape n x j) (copies.readCopy n t j) m =
        (copies.selectedCode n j).reply (copies.receiverTape n y j) (copies.readCopy n t j) m
      rcases lt_or_eq_of_le le with lt | eq
      · rw [same.later j lt]
      · have ij : i = j := Fin.ext eq
        rw [← ij]
        apply reply_after _ _ (selected_second K f n normal i) _ _ same.key same.branch same.second
        change (A K f).firstRounds n ≤ ((t.drop (i.val*span)).take span).length
        rw [List.length_take,List.length_drop]
        apply le_min
        · change (A K f).firstRounds n ≤ (A K f).firstRounds n+3+(A K f).secondRounds n+1
          omega
        · change i.val*span+(A K f).firstRounds n ≤ t.length at after
          omega
    · simp only [dite_eq_right bound]
  simp only [P,PublicStop.Rule.protocol,SharedCommitment.Copies.protocol,native]

section Continuation

variable {C : Circuit}
private abbrev Pos := Position C (P K f R) n

/-- Two live rows agree on every register and the entire transcript. Only
receiver coins consumed strictly before the cut can differ. -/
inductive Related : Option (Pos K f n R (C := C)) → Option (Pos K f n R (C := C)) → Prop where
  | abort : Related none none
  | live (t : Transcript) (c : C.Control) (s : State C.memory) (late : boundary K f n i ≤ t.length) :
      Related (some ⟨x,t,c,s⟩) (some ⟨y,t,c,s⟩)

private theorem related_reply (same : SameFuture K f n normal i x y) (t : Transcript) (c : C.Control)
    (s : State C.memory) (late : boundary K f n i ≤ t.length)
    (out : Option (Message × C.Control × State C.memory)) :
    Related K f n R i x y
      (reply C (P K f R) n (R.valid n) ⟨x,t,c,s⟩ out)
      (reply C (P K f R) n (R.valid n) ⟨y,t,c,s⟩ out) := by
  rcases out with _ | ⟨m,c',s'⟩
  · exact .abort
  · simp only [reply,exchange,reply_eq K f n normal R i x y same t m late]
    split <;> rename_i h <;> simp only [h,ite_true]
    · apply Related.live
      simpa using Nat.le_succ_of_le late
    · exact .abort

private theorem advance_bind {Z : Type} (same : SameFuture K f n normal i x y) (j : ℕ)
    {p q : Option (Pos K f n R (C := C))} (hpq : Related K f n R i x y p q)
    (u v : Option (Pos K f n R (C := C)) → PMF Z)
    (cont : ∀ a b, Related K f n R i x y a b → u a = v b) :
    ((process C (P K f R) n (R.valid n)).advance j p).bind u =
      ((process C (P K f R) n (R.valid n)).advance j q).bind v := by
  cases hpq with
  | abort => simpa [PrefixExecution.Process.advance] using cont none none .abort
  | live t c s late =>
    simp only [PrefixExecution.Process.advance,NativeSenderOpening.process,PMF.bind_map]
    congr 1
    funext out
    apply cont
    exact related_reply K f n normal R i x y same t c s late out

theorem suffix_eq {Z : Type} (same : SameFuture K f n normal i x y) (offset k : ℕ)
    {p q : Option (Pos K f n R (C := C))} (hpq : Related K f n R i x y p q)
    (u v : Option (Pos K f n R (C := C)) → PMF Z)
    (cont : ∀ a b, Related K f n R i x y a b → u a = v b) :
    (V19FirstHitContinuation.suffix (A K f) n R offset p k).bind u =
      (V19FirstHitContinuation.suffix (A K f) n R offset q k).bind v := by
  induction k generalizing offset p q with
  | zero => simpa [V19FirstHitContinuation.suffix] using cont p q hpq
  | succ k ih =>
    rw [V19RecordingTransfer.suffix_first,V19RecordingTransfer.suffix_first]
    simp only [PMF.bind_bind]
    apply advance_bind K f n normal R i x y same offset hpq
    exact fun a b ab => ih _ ab

end Continuation

section Words

open V19PublicKey V19OrderedArrival V19RecordedRun
variable {C : Circuit} (D : Recording C) (I : Index F) (R : PublicStop.Rule)
  (i : Fin ((A I.wire f).copies.count n)) {W : ℕ}
  (slots : D.Memory → Fin ((A I.wire f).copies.count n) → Slots F n W)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  (normal : (A I.wire f).normal n = true) (x y : Tape (A I.wire f) n)
private abbrev cut := V19PreKeyExecution.boundary (A I.wire f) n i

theorem physicalRead_eq (same : SameFuture I.wire f n normal i x y) (m : Saved D)
    (late : cut f n I i ≤ m.transcript.length) :
    V19OrderedFresh.physicalRead I f D R n i slots L negate positive x (some m) =
      V19OrderedFresh.physicalRead I f D R n i slots L negate positive y (some m) := by
  have mask := reply_eq I.wire f n normal R i x y same m.transcript m.emission.digest late
  have key : complete D (A I.wire f) n R x (some m) = complete D (A I.wire f) n R y (some m) := by
    simp only [complete,wire,mask]
  unfold V19OrderedFresh.physicalRead V19OrderedFresh.unfilteredTerminal
  rw [key]
  cases got : complete D (A I.wire f) n R y (some m) with
  | none => rfl
  | some p =>
    have atRow : cut f n I i ≤ p.transcript.length := by
      dsimp only [complete,answer] at got
      split at got
      · obtain rfl := Option.some.inj got
        simpa using Nat.le_succ_of_le late
      · contradiction
    simp only [PMF.bind_bind]
    congr 1
    funext out
    apply suffix_eq I.wire f n normal R i x y same
    · cases out with
      | none => exact .abort
      | some e =>
        have digest := reply_eq I.wire f n normal R i x y same p.transcript e.digest atRow
        simp only [V19RecordingTransfer.unfilteredPosition,Option.bind_some,answer,wire,digest]
        split <;> rename_i h <;> simp only [h,ite_true,Option.map_some,Option.map_none]
        · apply Related.live
          simpa using Nat.le_succ_of_le atRow
        · exact .abort
    · intro a b ab
      cases ab with
      | abort => rfl
      | live t c s _ =>
        let px : Position C (P I.wire f R) n := ⟨x,t,c,s⟩
        unfold V19ForcedCertificate.freshRead V19ForcedCertificate.reflectedWords
        dsimp only
        cases header : ((A I.wire f).setup n).parseHeader (r₁ := (A I.wire f).firstRounds n)
            ((A I.wire f).copies.readCopy n t i) with
        | none =>
          erw [V19NativeTrial.parse_missing I f C R n i px normal header]
        | some head =>
          erw [V19NativeTrial.parse_present I f C R n i px normal head header]
          by_cases yes : head.second = true <;> simp only [yes, dite_true] <;> rfl

end Words

end
end OwfCommit.V19PastCoins
