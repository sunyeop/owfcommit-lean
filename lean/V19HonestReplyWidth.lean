import V19SharedOpeningCapacity
import V19HonestTapeCost

/-! The stopped v19 receiver sends either a fixed-width key, a single
bit, an empty reply, or a scheduled triangular IH row. The bound holds
even on malformed transcripts. -/
namespace OwfCommit.V19HonestReplyWidth
open ClassicalInteraction SharedCommitment TwoPhaseCommitment NativeHonestTree NativeTape.Reader
open ArgumentReduction HonestOpening V19PublicKey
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

private theorem normal_bound {n d pred : ℕ} (f : Bits n → Bits d) (h : V19Parameters.output n 0 < n)
    (target : Message → Message → Message) (mask : Message → Message → Bool) (θ : V19Parameters.Grid n (pred+1)) :
    TreeBound (7 * V19Cost.nodeWidthBound n (pred+1) d) (V19Grid.normalCode f h target mask θ) := by
  unfold V19Grid.normalCode
  apply changeRounds
  let shape := V19Parameters.tree d θ h (Nat.zero_lt_succ _)
  let v := V19Cost.nodeWidthBound n (pred+1) d
  let u := table (firstSources shape ++ firstParents shape)
  let w := table (secondOrder shape)
  let tape (x : Bits (receiver (V19Grid.normalShape d pred h)).width) :=
    splitTape u.width w.width (V19Grid.prefixBits
      (V19Grid.clock_width_agreement (d := d) θ (V19Grid.firstVariant h) h (Nat.zero_lt_succ _)).2.2.le x)
  obtain ⟨sources,parents,second⟩ := V19Cost.fits_jobs shape (V19Cost.tree_fits (d := d) θ h (Nat.zero_lt_succ _))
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
def bound (key : V19Grid.KeyWire F) (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (key.width n) (max 1 (7 * V19Cost.nodeWidthBound n (F.width n) (d n)))

private theorem scheduled_bound (key : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (h : V19Parameters.output n 0 < n) (i : Fin ((V19Grid.schedule key f).copies.count n)) :
    let A := V19Grid.schedule key f
    TreeBound (7 * V19Cost.nodeWidthBound n (F.width n) (d n))
      (A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2) := by
  apply V19Grid.threshold_induction key f n h _ _ (fun _ {_ _ _ _ _ _} T => TreeBound _ T)
  intro θ
  rw [← V19Grid.rootWidth (F := F) h]
  exact normal_bound (f n) h (key.target n) V19Mask.bitHash θ

private theorem padded_reply (key : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (r : Bits ((V19StoppedSecurity.padded key f).receiverCoins n)) (t : Transcript) (m : Message) :
    ((V19StoppedSecurity.padded key f).reply n r t m).length ≤ bound key d n := by
  let A := V19Grid.schedule key f
  change (if A.normal n then A.copies.replyCopy n r t m else []).length ≤ _
  split
  · rename_i normal
    have active : V19Parameters.output n 0 < n := (V19Grid.normal_iff key f n).mp normal
    by_cases idx : t.length / A.copies.span n < A.copies.count n
    · simp only [Copies.replyCopy, dite_eq_left idx]
      let i : Fin (A.copies.count n) := ⟨t.length / A.copies.span n,idx⟩
      change ((A.setup n).replyWire (A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2)
        (A.copies.receiverTape n r i) (A.copies.readCopy n t i) m).length ≤ _
      apply copy_bound _ _ _ _ (scheduled_bound key f n active i)
      · rw [V19Grid.keyWidth key f n]
        exact le_max_left ..
      · exact (le_max_left 1 _).trans (le_max_right ..)
      · exact (le_max_right 1 _).trans (le_max_right ..)
    · simp [Copies.replyCopy,idx]
  · simp

theorem reply_length (key : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ)
    (r : Bits ((V19PublicTheorem.protocol key f).receiverCoins n)) (t : Transcript) (m : Message) :
    ((V19PublicTheorem.protocol key f).reply n r t m).length ≤ bound key d n := by
  change (if (V19Abort.rule key f).valid n t && (V19Abort.rule key f).senderOK n t m then
    (V19StoppedSecurity.padded key f).reply n r t m else []).length ≤ _
  split
  · exact padded_reply key f n r t m
  · simp

open private OwfCommit.V19HonestTapeCost.Poly.mono OwfCommit.V19HonestTapeCost.Poly.add
  OwfCommit.V19HonestTapeCost.Poly.mul OwfCommit.V19HonestTapeCost.Poly.constant from V19HonestTapeCost

local notation "polyAdd" => OwfCommit.V19HonestTapeCost.Poly.add
local notation "polyMul" => OwfCommit.V19HonestTapeCost.Poly.mul
local notation "polyConstant" => OwfCommit.V19HonestTapeCost.Poly.constant
local notation "polyMono" => OwfCommit.V19HonestTapeCost.Poly.mono

theorem polynomial (key : V19Grid.KeyWire F) (keyWidth : HonestArgumentCost.Polynomial key.width)
    (hash : HonestArgumentCost.Polynomial F.input) (image : HonestArgumentCost.Polynomial d) :
    HonestArgumentCost.Polynomial (bound key d) := by
  have n : HonestArgumentCost.Polynomial id := ⟨1,1,by simp [id]⟩
  have root : HonestArgumentCost.Polynomial F.width := polyMono (polyMul n hash) (fun k =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses k)))
  have label : HonestArgumentCost.Polynomial (fun n => V19Cost.nodeWidthBound n (F.width n) (d n)) :=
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
  polynomial I.wire (OwfCommit.V19HonestTapeCost.Poly.add index hash) hash image

theorem codecBounds {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    (key : V19Grid.KeyWire F) (f : FunctionFamily d) (A : V19SharedOpening.GraphProgram R) (n : ℕ) :
    V19NPEncodedProgram.Bounds (V19SharedOpening.graphFamily R) D V19SharedOpening.graphGenerators key f A n
      (V19SharedOpeningCapacity.widths A n (bound key d n)) :=
  V19SharedOpeningCapacity.codecBounds D key f A n (bound key d n) (fun r t m _ _ => reply_length key f n r t m)

end
end OwfCommit.V19HonestReplyWidth
