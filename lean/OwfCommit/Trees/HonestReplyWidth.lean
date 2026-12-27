import OwfCommit.Model.SharedOpeningCapacity
import OwfCommit.Trees.HonestTapeCost

/-!
Bound the receiver's reply even on malformed transcripts. Its possible replies are a
fixed-width key, a bit, the empty word and a scheduled row of the triangular interactive
hash.
-/
namespace OwfCommit.HonestReplyWidth
open ClassicalInteraction SharedCommitment TwoPhaseCommitment NativeHonestTree NativeTape.Reader
open ArgumentReduction HonestOpening PublicHashKey
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem rowReplies_length {m k : ℕ} (p : ℕ) (rows : InteractiveHashing.Rows m k) :
    ∀ word ∈ rowReplies p rows, word.length ≤ p+k+m := by
  induction m generalizing p with
  | zero => simp [rowReplies]
  | succ m ih =>
    obtain ⟨row,tail⟩ := rows
    intro word mem
    rw [rowReplies,List.mem_cons,List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · simp [InteractiveHashing.encodeRow]
      omega
    · simp
    · exact (ih (p+1) tail word mem).trans_eq (by omega)

private theorem repliesTo_length (v : ℕ) (rows : RowTape) (jobs : Jobs)
    (fits : ∀ j ∈ jobs, (j : ℕ × NodeSpec).2.inputWidth ≤ v) :
    ∀ word ∈ repliesTo rows jobs, word.length ≤ 7*v := by
  intro word mem
  obtain ⟨⟨id,N⟩, job, packet⟩ := List.mem_flatMap.mp mem
  have length := rowReplies_length 0 (rows id N) word packet
  have width := fits (id,N) job
  change N.inputWidth ≤ v at width
  have io := N.outputFit
  unfold NodeSpec.challenges at length
  omega

private theorem fixedReply_length (w : ℕ) (words : List Message) (t : Transcript) (m : Message)
    (bounded : ∀ word ∈ words, word.length ≤ w) : (fixedReply words t m).length ≤ w := by
  unfold fixedReply
  cases read : words[t.length]? with
  | none => simp
  | some word => exact bounded word (List.mem_of_getElem? read)

private def TreeBound (v : ℕ) {H input a b s r : _} (T : TreeCode H input a b s r) : Prop :=
  (∀ x t m, (T.firstReply x t m).length ≤ v) ∧ (∀ x first t m, (T.secondReply x first t m).length ≤ v)

private theorem changeRounds {H input a b a' b' s r : _} (v : ℕ) (ha : a = a') (hb : b = b')
    (T : TreeCode H input a b s r) (bounded : TreeBound v T) :
    TreeBound v (ha ▸ hb ▸ T : TreeCode H input a' b' s r) := by
  cases ha
  cases hb
  exact bounded

private theorem normal_bound {n d pred : ℕ} (f : Bits n → Bits d) (h : ThresholdParameters.output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : ThresholdParameters.Grid n (pred+1)) :
    TreeBound (7 * ExchangeCost.nodeWidthBound n (pred+1) d) (ProtocolGrid.normalCode f h target mask θ) := by
  unfold ProtocolGrid.normalCode
  apply changeRounds
  let shape := ThresholdParameters.tree d θ h (Nat.zero_lt_succ _)
  let v := ExchangeCost.nodeWidthBound n (pred+1) d
  let u := table (firstSources shape ++ firstParents shape)
  let w := table (secondOrder shape)
  let tape (x : Bits (receiver (ProtocolGrid.normalShape d pred h)).width) :=
    splitTape u.width w.width (ProtocolGrid.prefixBits
      (ProtocolGrid.clock_width_agreement (d := d) θ (ProtocolGrid.firstVariant h) h (Nat.zero_lt_succ _)).2.2.le x)
  obtain ⟨sources,parents,second⟩ := ExchangeCost.fits_jobs shape (ExchangeCost.tree_fits (d := d) θ h (Nat.zero_lt_succ _))
  constructor
  · intro x t m
    change (fixedReply (repliesTo (u.read (tape x).1) (firstSources shape ++ firstParents shape)) t m).length ≤ 7*v
    apply fixedReply_length
    apply repliesTo_length
    intro job mem
    rcases List.mem_append.mp mem with src | parent
    · exact sources job src
    · exact parents job parent
  · intro x first t m
    change (fixedReply (repliesTo (w.read (tape x).2) (secondOrder shape)) t m).length ≤ 7*v
    exact fixedReply_length _ _ _ _ (repliesTo_length v _ _ second)

private theorem map_getD_length {X : Type} (source : Option X) (reply : X → Message) (w : ℕ)
    (bounded : ∀ x, (reply x).length ≤ w) : ((source.map reply).getD []).length ≤ w := by
  cases source with
  | none => simp
  | some x => exact bounded x

private theorem copy_bound {H input a b s r : _} (S : CopySetup H input) (T : TreeCode H input a b s r)
    (v w : ℕ) (tree : TreeBound v T) (key : S.keyWidth ≤ w) (ack : 1 ≤ w) (replies : v ≤ w)
    (x : Bits (S.receiverCoins r)) (t : Transcript) (m : Message) : (S.replyWire T x t m).length ≤ w := by
  unfold CopySetup.replyWire
  split
  · exact (tree.1 _ _ _).trans replies
  · split
    · split
      · simpa only [List.length_ofFn] using key
      · simp
    · split
      · simpa only [List.length_singleton] using ack
      · simp
    · apply map_getD_length
      intro header
      split <;> simpa only [List.length_singleton] using ack
    · split
      · apply map_getD_length
        rintro ⟨_, first⟩
        exact (tree.2 _ first _ _).trans replies
      · simp

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

/-- Maximum of the serialized key width, an acknowledgement bit, and the
full label width of any scheduled tree node. -/
def bound (key : ProtocolGrid.KeyWire F) (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (key.width n) (max 1 (7 * ExchangeCost.nodeWidthBound n (F.width n) (d n)))

private theorem scheduled_bound (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (h : ThresholdParameters.output n 0 < n) (i : Fin ((ProtocolGrid.schedule key f).copies.count n)) :
    let A := ProtocolGrid.schedule key f
    TreeBound (7 * ExchangeCost.nodeWidthBound n (F.width n) (d n))
      (A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2) := by
  apply ProtocolGrid.threshold_induction key f n h _ _ (fun _ {_ _ _ _ _ _} T => TreeBound _ T)
  intro θ
  rw [← ProtocolGrid.rootWidth (F := F) h]
  exact normal_bound (f n) h (key.target n) ToeplitzMask.bitHash θ

private theorem padded_reply (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (r : Bits ((StoppedSecurity.padded key f).receiverCoins n)) (t : Transcript) (m : Message) :
    ((StoppedSecurity.padded key f).reply n r t m).length ≤ bound key d n := by
  let A := ProtocolGrid.schedule key f
  change (if A.normal n then A.copies.replyCopy n r t m else []).length ≤ _
  split
  · rename_i normal
    have active : ThresholdParameters.output n 0 < n := (ProtocolGrid.normal_iff key f n).mp normal
    by_cases idx : t.length / A.copies.span n < A.copies.count n
    · simp only [Copies.replyCopy, dite_eq_left idx]
      let i : Fin (A.copies.count n) := ⟨t.length / A.copies.span n,idx⟩
      change ((A.setup n).replyWire (A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2)
        (A.copies.receiverTape n r i) (A.copies.readCopy n t i) m).length ≤ _
      apply copy_bound _ _ _ _ (scheduled_bound key f n active i)
      · rw [ProtocolGrid.keyWidth key f n]
        exact le_max_left ..
      · exact (le_max_left 1 _).trans (le_max_right ..)
      · exact (le_max_right 1 _).trans (le_max_right ..)
    · simp [Copies.replyCopy,idx]
  · simp

theorem reply_length (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (r : Bits ((PublicTheorem.protocol key f).receiverCoins n)) (t : Transcript) (m : Message) :
    ((PublicTheorem.protocol key f).reply n r t m).length ≤ bound key d n := by
  change (if (ExchangeGrammar.rule key f).valid n t && (ExchangeGrammar.rule key f).senderOK n t m then
    (StoppedSecurity.padded key f).reply n r t m else []).length ≤ _
  split
  · exact padded_reply key f n r t m
  · simp

open private OwfCommit.HonestTapeCost.Poly.mono OwfCommit.HonestTapeCost.Poly.add
  OwfCommit.HonestTapeCost.Poly.mul OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

local notation "polyAdd" => OwfCommit.HonestTapeCost.Poly.add
local notation "polyMul" => OwfCommit.HonestTapeCost.Poly.mul
local notation "polyConstant" => OwfCommit.HonestTapeCost.Poly.constant
local notation "polyMono" => OwfCommit.HonestTapeCost.Poly.mono

theorem polynomial (key : ProtocolGrid.KeyWire F) (keyWidth : HonestArgumentCost.Polynomial key.width)
    (hash : HonestArgumentCost.Polynomial F.input) (image : HonestArgumentCost.Polynomial d) :
    HonestArgumentCost.Polynomial (bound key d) := by
  have n : HonestArgumentCost.Polynomial id := ⟨1,1,by simp [id]⟩
  have root : HonestArgumentCost.Polynomial F.width := polyMono (polyMul n hash) (fun k =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses k)))
  have label : HonestArgumentCost.Polynomial (fun n => ExchangeCost.nodeWidthBound n (F.width n) (d n)) :=
    polyAdd (polyAdd (polyAdd n image) (polyMul (polyConstant 7) n)) (polyMul root n)
  apply polyMono (polyAdd keyWidth (polyAdd (polyConstant 1) (polyMul (polyConstant 7) label)))
  intro t
  unfold bound
  apply max_le
  · omega
  · apply max_le <;> omega

theorem polynomial_index (I : Index F) (index : HonestArgumentCost.Polynomial I.length)
    (hash : HonestArgumentCost.Polynomial F.input) (image : HonestArgumentCost.Polynomial d) :
    HonestArgumentCost.Polynomial (bound I.wire d) :=
  polynomial I.wire (OwfCommit.HonestTapeCost.Poly.add index hash) hash image

theorem codecBounds {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (A : SharedOpening.GraphProgram R) (n : ℕ) :
    NPEncodedProgram.Bounds (SharedOpening.graphFamily R) D SharedOpening.graphGenerators key f A n
      (SharedOpeningCapacity.widths A n (bound key d n)) :=
  SharedOpeningCapacity.codecBounds D key f A n (bound key d n) (fun r t m _ _ => reply_length key f n r t m)

end
end OwfCommit.HonestReplyWidth
