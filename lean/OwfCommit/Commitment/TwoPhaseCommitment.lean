import OwfCommit.Commitment.SharedCommitment
import OwfCommit.Hashing.InteractiveHashing

/-!
# The two phases of a tree commitment

The first opening reveals tree records and leaf images while keeping the preimages private.
The second phase requires a verified first opening. Every accepted second opening agrees with
that record and the public mask.
-/
namespace OwfCommit.TwoPhaseCommitment

open HonestOpening SharedCommitment
open scoped Function

def step (send : Transcript → Message) (reply : Transcript → Message → Message)
    (t : Transcript) : Transcript :=
  let m := send t
  t ++ [(m, reply t m)]

private theorem step_length (send : Transcript → Message) (reply : Transcript → Message → Message)
    (k : ℕ) : ((step send reply)^[k] []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', step, ih]

/-- The first opening discloses only first-phase records and leaf images. -/
inductive FirstTree where
  | leaf (record : NodeRecord) (image : Message)
  | parent (record : NodeRecord) (arity : ℕ) (child : Fin arity → FirstTree)

namespace FirstTree

def index : FirstTree → Message
  | .leaf p _ | .parent p _ _ => p.index

def ofTree : Tree → FirstTree
  | .leaf p _ y _ => .leaf p y
  | .parent p _ arity children => .parent p arity fun i => ofTree (children i)

@[simp] theorem ofTree_index (t : Tree) : (ofTree t).index = t.firstIndex := by
  cases t <;> rfl

/-- Check the label at each node against its leaf image or the recorded
indices of its children. The opening contains no second-phase preimages. -/
def verify (H : Primitives) : FirstTree → Bool
  | .leaf p y => labelMatches H p y
  | .parent p _ children =>
    labelMatches H p ((List.ofFn fun i => (children i).index).flatten) &&
      (List.ofFn fun i => (children i).verify H).all id

theorem ofTree_verified {H : Primitives} {t : Tree} (h : LocalEquations H t) :
    (ofTree t).verify H = true := by
  induction h with
  | leaf p q x h₁ h₂ => exact h₁
  | parent p q children h₁ h₂ eqs ih =>
    simp [ofTree, verify, show
      labelMatches H p ((List.ofFn fun i => (children i).firstIndex).flatten) = true from h₁, ih]

end FirstTree

/-- Records from the two tree phases, before the outer protocol assigns
the committed string or bit. -/
structure HonestTree (H : Primitives) (input : ℕ) where
  tree : Tree
  first : Bits (input + 1)
  second : Bits (input + 1)
  firstIndex : tree.firstIndex = List.ofFn first
  secondIndex : tree.secondIndex = List.ofFn second
  nodes : LocalEquations H tree

/-- The local tree operations. A first opening contains only the first-phase
records. The second codec reads this public opening to check the leaf images. -/
structure TreeCode (H : Primitives) (input r₁ r₂ sender receiver : ℕ) where
  First : Type
  firstSend : Bits sender → Transcript → Message
  firstReply : Bits receiver → Transcript → Message → Message
  firstPrivate : Bits sender → Transcript → Bits (input + 1)
  firstOpen : Bits sender → Transcript → Message
  firstFromTree : Tree → First
  firstProof : First → FirstTree
  firstProjection : ∀ t, firstProof (firstFromTree t) = FirstTree.ofTree t
  firstRoot : First → Bits (input + 1)
  firstWire : FirstTree → Transcript
  firstEncode : First → Message
  firstDecode : Message → Option First
  firstCodec : ∀ f, firstDecode (firstEncode f) = some f
  secondSend : Bits sender → First → Transcript → Message
  secondReply : Bits receiver → First → Transcript → Message → Message
  secondPrivate : Bits sender → First → Transcript → Bits (input + 1)
  secondOpen : Bits sender → First → Transcript → Message
  secondWire : Tree → Transcript
  secondEncode : Tree → Message
  secondDecode : First → Message → Option Tree
  secondCodec : ∀ t, secondDecode (firstFromTree t) (secondEncode t) = some t
  honest : Bits sender → Bits receiver → HonestTree H input
  honestFirst : ∀ s r,
    let run := honest s r
    let f := firstFromTree run.tree
    let t := (step (firstSend s) (firstReply r))^[r₁] []
    firstWire (firstProof f) = t ∧ firstRoot f = run.first ∧
      firstPrivate s t = run.first ∧ firstOpen s t = firstEncode f
  honestSecond : ∀ s r,
    let run := honest s r
    let f := firstFromTree run.tree
    let t := (step (secondSend s f) (secondReply r f))^[r₂] []
    secondWire run.tree = t ∧ secondPrivate s f t = run.second ∧
      secondOpen s f t = secondEncode run.tree

structure CopySetup (H : Primitives) (input : ℕ) where
  keyWidth : ℕ
  seedWidth : ℕ
  outputWidth : ℕ
  hashWidth : ∀ (k : Bits keyWidth) (σ : Bits (input + 1)),
    (H.targetHash (List.ofFn k) (List.ofFn σ)).length = outputWidth

private def left {a b : ℕ} (t : Bits (a + b)) : Bits a := t ∘ Fin.castAdd b
private def right {a b : ℕ} (t : Bits (a + b)) : Bits b := t ∘ Fin.natAdd a

def splitTape (a b : ℕ) : Bits (a + b) ≃ (Bits a × Bits b) where
  toFun t := (left t, right t)
  invFun p j := Sum.elim p.1 p.2 ((finSumFinEquiv (m := a) (n := b)).symm j)
  left_inv t := by
    funext j
    let e := finSumFinEquiv (m := a) (n := b)
    obtain ⟨k, rfl⟩ := e.surjective j
    change Sum.elim (left t) (right t) (e.symm (e k)) = _
    rw [Equiv.symm_apply_apply]
    cases k <;> rfl
  right_inv p := by
    let e := finSumFinEquiv (m := a) (n := b)
    apply Prod.ext <;> funext j
    · change Sum.elim p.1 p.2 (e.symm (e (.inl j))) = p.1 j
      rw [Equiv.symm_apply_apply]
      rfl
    · change Sum.elim p.1 p.2 (e.symm (e (.inr j))) = p.2 j
      rw [Equiv.symm_apply_apply]
      rfl

private def bitTape : Bits 1 ≃ Bool where
  toFun w := w 0
  invFun b _ := b
  left_inv w := by
    funext i
    exact congrArg w (Subsingleton.elim 0 i)
  right_inv _ := rfl

namespace CopySetup

variable {H input r₁ r₂ sender receiver} (S : CopySetup H input)
  (T : TreeCode H input r₁ r₂ sender receiver)

abbrev senderCoins (sender : ℕ) : ℕ := input + 1 + (S.seedWidth + sender)
abbrev receiverCoins (receiver : ℕ) : ℕ := S.keyWidth + (1 + receiver)
abbrev rounds : ℕ := r₁ + 3 + r₂ + 1

variable (s : Bits (S.senderCoins sender)) (r : Bits (S.receiverCoins receiver))

def sigma : Bits (input + 1) := left s
def seed : Bits S.seedWidth := left (right s)
def senderTreeTape : Bits sender := right (right s)
def key : Bits S.keyWidth := left r
def branch : Bool := (left (right r) : Bits 1) 0
def receiverTreeTape : Bits receiver := right (right r)

/-- The sender independently samples the string, bit-hash seed and tree tape. -/
def senderTapeEquiv : Bits (S.senderCoins sender) ≃
    Bits (input + 1) × Bits S.seedWidth × Bits sender :=
  (splitTape _ _).trans (Equiv.prodCongr (Equiv.refl _) (splitTape _ _))

/-- The receiver's key tape and branch bit occupy distinct coordinates. -/
def receiverTapeEquiv : Bits (S.receiverCoins receiver) ≃
    Bits S.keyWidth × Bool × Bits receiver :=
  (splitTape _ _).trans
    (Equiv.prodCongr (Equiv.refl _) ((splitTape _ _).trans (Equiv.prodCongr bitTape (Equiv.refl _))))

@[simp] theorem senderTapeEquiv_apply :
    S.senderTapeEquiv s = (S.sigma s, S.seed s, S.senderTreeTape s) := rfl

@[simp] theorem receiverTapeEquiv_apply :
    S.receiverTapeEquiv r = (S.key r, S.branch r, S.receiverTreeTape r) := rfl

structure Header (input keyWidth : ℕ) where
  mask : Bits (input + 1)
  key : Bits keyWidth
  hash : Message
  second : Bool

def firstPart (t : Transcript) : Transcript := t.take r₁
def secondPart (t : Transcript) : Transcript := (t.drop (r₁ + 3)).take r₂

def maskKey (t : Transcript) : Option (Bits (input + 1) × Bits S.keyWidth) :=
  match t.drop r₁ with
  | (m, k) :: _ => do
    let p ← InteractiveHashing.decodeBits (input + 1) m
    let key ← InteractiveHashing.decodeBits S.keyWidth k
    pure (p, key)
  | [] => none

def parseHeader (t : Transcript) : Option (Header input S.keyWidth) :=
  match t.drop r₁ with
  | (m, k) :: (y, [b]) :: _ => do
    let p ← InteractiveHashing.decodeBits (input + 1) m
    let key ← InteractiveHashing.decodeBits S.keyWidth k
    if y.length = S.outputWidth then some ⟨p, key, y, b⟩ else none
  | _ => none

def checkedFirst (t : Transcript) (head : Header input S.keyWidth)
    (word : Message) : Option (Bits (input + 1) × T.First) := do
  let (sigmaWord, firstWord) ← GraphWire.takeExact (input + 1) word
  let σ ← InteractiveHashing.decodeBits (input + 1) sigmaWord
  let f ← T.firstDecode firstWord
  if (T.firstEncode f == firstWord) && (T.firstWire (T.firstProof f) == firstPart (r₁ := r₁) t) &&
      (T.firstProof f).verify H && ((T.firstProof f).index == List.ofFn (T.firstRoot f)) &&
      (List.ofFn (maskString (T.firstRoot f) σ) == List.ofFn head.mask) &&
      (H.targetHash (List.ofFn head.key) (List.ofFn σ) == head.hash) then
    some (σ, f)
  else none

private def parseMasked (word : Message) : Option (Bits S.seedWidth × Bool) :=
  match GraphWire.takeExact S.seedWidth word with
  | some (seedWord, [p]) => (InteractiveHashing.decodeBits S.seedWidth seedWord).map fun seed => (seed, p)
  | _ => none

def recordedFirst (t : Transcript) : Option (Bits (input + 1) × T.First) := do
  let head ← S.parseHeader (r₁ := r₁) t
  if !head.second then none else
    match (t.drop r₁).drop 2 with
    | (word, [true]) :: _ => S.checkedFirst T t head word
    | _ => none

def sendWire (b : Bool) (s : Bits (S.senderCoins sender)) (t : Transcript) : Message :=
  if t.length < r₁ then T.firstSend (S.senderTreeTape s) t else
    match t.length - r₁ with
    | 0 => List.ofFn (maskString (T.firstPrivate (S.senderTreeTape s) (firstPart (r₁ := r₁) t))
        (S.sigma s))
    | 1 => ((S.maskKey (r₁ := r₁) t).map fun (_, k) =>
        H.targetHash (List.ofFn k) (List.ofFn (S.sigma s))).getD []
    | 2 => ((S.parseHeader (r₁ := r₁) t).map fun head =>
        if head.second then List.ofFn (S.sigma s) ++
          T.firstOpen (S.senderTreeTape s) (firstPart (r₁ := r₁) t)
        else List.ofFn (S.seed s) ++ [b.xor (H.bitHash (List.ofFn (S.seed s))
          (List.ofFn (S.sigma s)))]).getD []
    | k + 3 => ((S.recordedFirst T t).map fun (_, first) =>
        if k < r₂ then
          T.secondSend (S.senderTreeTape s) first (secondPart (r₁ := r₁) (r₂ := r₂) t)
        else if k = r₂ then
          List.ofFn (maskBit (T.secondPrivate (S.senderTreeTape s) first
            (secondPart (r₁ := r₁) (r₂ := r₂) t)) b)
        else []).getD []

def replyWire (r : Bits (S.receiverCoins receiver)) (t : Transcript) (m : Message) : Message :=
  if t.length < r₁ then T.firstReply (S.receiverTreeTape r) t m else
    match t.length - r₁ with
    | 0 => if (InteractiveHashing.decodeBits (input + 1) m).isSome then List.ofFn (S.key r) else []
    | 1 => if (S.maskKey (r₁ := r₁) t).isSome && (m.length == S.outputWidth) then [S.branch r] else []
    | 2 => ((S.parseHeader (r₁ := r₁) t).map fun head =>
        if head.second then [(S.checkedFirst T t head m).isSome]
        else [(S.parseMasked m).isSome]).getD []
    | k + 3 => if k < r₂ then
        ((S.recordedFirst T t).map fun (_, first) =>
          T.secondReply (S.receiverTreeTape r) first (secondPart (r₁ := r₁) (r₂ := r₂) t) m).getD []
      else []

private def reveal (b : Bool) (s : Bits (S.senderCoins sender)) (t : Transcript) : Message :=
  ((S.parseHeader (r₁ := r₁) t).bind fun head =>
    if head.second then (S.recordedFirst T t).map fun (_, f) =>
      b :: T.secondOpen (S.senderTreeTape s) f (secondPart (r₁ := r₁) (r₂ := r₂) t)
    else some (b :: List.ofFn (S.sigma s))).getD []

private def decode (t : Transcript) (w : Message) : Option (Copy input) := do
  if t.length ≠ rounds (r₁ := r₁) (r₂ := r₂) then none else
    let head ← S.parseHeader (r₁ := r₁) t
    let (b, tail) ← match w with | [] => none | b :: tail => some (b, tail)
    match (t.drop r₁).drop 2 with
    | (word, [true]) :: rest =>
      if head.second then do
        let (σ, f) ← S.checkedFirst T t head word
        let (maskWord, ack) ← rest[r₂]?
        if ack ≠ [] then none else
          let p₂ ← InteractiveHashing.decodeBits (input + 1) maskWord
          let tree ← T.secondDecode f tail
          let d₂ ← InteractiveHashing.decodeBits (input + 1) tree.secondIndex
          if (T.secondEncode tree == tail) && (T.firstEncode (T.firstFromTree tree) == T.firstEncode f) &&
              (T.secondWire tree == secondPart (r₁ := r₁) (r₂ := r₂) t) &&
              (tree.firstIndex == List.ofFn (T.firstRoot f)) &&
              (List.ofFn (maskBit d₂ b) == maskWord) && tree.verify H then
            some (.branch2 b (List.ofFn head.key) σ (T.firstRoot f) d₂ head.mask p₂ head.hash tree)
          else none
      else do
        if !(rest.all (fun p => p.1.isEmpty && p.2.isEmpty)) then none else
          let (seed, p) ← S.parseMasked word
          let σ ← InteractiveHashing.decodeBits (input + 1) tail
          if (H.targetHash (List.ofFn head.key) (List.ofFn σ) == head.hash) &&
              (b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ)) == p) then
            some (.branch1 b (List.ofFn head.key) (List.ofFn seed) σ head.hash p)
          else none
    | _ => none

section Honest

variable (b : Bool) (s : Bits (S.senderCoins sender)) (r : Bits (S.receiverCoins receiver))

private def honestTree := T.honest (S.senderTreeTape s) (S.receiverTreeTape r)
private def firstData : T.First := T.firstFromTree (S.honestTree T s r).tree
private def firstTape : Transcript :=
  (step (T.firstSend (S.senderTreeTape s)) (T.firstReply (S.receiverTreeTape r)))^[r₁] []
private def secondTape : Transcript :=
  (step (T.secondSend (S.senderTreeTape s) (S.firstData T s r))
    (T.secondReply (S.receiverTreeTape r) (S.firstData T s r)))^[r₂] []
private def firstMask : Bits (input + 1) := maskString (S.honestTree T s r).first (S.sigma s)
private def digest : Message := H.targetHash (List.ofFn (S.key r)) (List.ofFn (S.sigma s))
private def honestHeader : Header input S.keyWidth :=
  ⟨S.firstMask T s r, S.key r, S.digest s r, S.branch r⟩

private def keyRead : Transcript := [(List.ofFn (S.firstMask T s r), List.ofFn (S.key r))]
private def hashRead : Transcript := S.keyRead T s r ++ [(S.digest s r, [S.branch r])]

private def choiceWord : Message :=
  if S.branch r then List.ofFn (S.sigma s) ++ T.firstEncode (S.firstData T s r)
  else List.ofFn (S.seed s) ++ [b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn (S.sigma s)))]

private def afterChoice : Transcript := S.hashRead T s r ++ [(S.choiceWord T b s r, [true])]

private def finish : Transcript :=
  if S.branch r then S.secondTape T s r ++ [(List.ofFn (maskBit (S.honestTree T s r).second b), [])]
  else List.replicate (r₂ + 1) ([], [])

private def honestWire : Transcript := S.firstTape T s r ++ S.afterChoice T b s r ++ S.finish T b s r

private def honestCopy : HonestCopy H input :=
  if S.branch r then .branch2 (List.ofFn (S.key r)) (S.sigma s)
    (S.honestTree T s r).first (S.honestTree T s r).second (S.honestTree T s r).tree
    (S.honestTree T s r).firstIndex (S.honestTree T s r).secondIndex (S.honestTree T s r).nodes
  else .branch1 (List.ofFn (S.key r)) (List.ofFn (S.seed s)) (S.sigma s)

private theorem firstTape_length : (S.firstTape T s r).length = r₁ := step_length _ _ _
private theorem secondTape_length : (S.secondTape T s r).length = r₂ := step_length _ _ _

private theorem takeFirst (a : Transcript) :
    firstPart (r₁ := r₁) (S.firstTape T s r ++ a) = S.firstTape T s r := by
  unfold firstPart
  rw [List.take_append_of_le_length (S.firstTape_length T s r).symm.le]
  exact List.take_of_length_le (S.firstTape_length T s r).le

private theorem dropFirst (a : Transcript) : (S.firstTape T s r ++ a).drop r₁ = a := by
  rw [List.drop_append, List.drop_of_length_le (S.firstTape_length T s r).le,
    Nat.sub_eq_zero_of_le (S.firstTape_length T s r).symm.le,
    List.drop_zero, List.nil_append]

private theorem timeFirst (a : Transcript) : (S.firstTape T s r ++ a).length - r₁ = a.length := by
  rw [List.length_append, S.firstTape_length T s r, Nat.add_sub_cancel_left]

private theorem afterChoice_length : (S.afterChoice T b s r).length = 3 := rfl

private theorem afterChoice_time (a : Transcript) :
    (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length = r₁ + 3 + a.length := by
  simp [List.length_append, S.firstTape_length T s r, S.afterChoice_length T b s r, Nat.add_assoc]

private theorem takeSecond (a : Transcript) :
    secondPart (r₁ := r₁) (r₂ := r₂) (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) =
      a.take r₂ := by
  unfold secondPart
  have hn : (S.firstTape T s r).length ≤ r₁ + 3 := (S.firstTape_length T s r).le.trans (by omega)
  rw [List.drop_append, List.drop_of_length_le hn, List.nil_append,
    S.firstTape_length T s r, Nat.add_sub_cancel_left]
  rw [List.drop_append, S.afterChoice_length T b s r, Nat.sub_self, List.drop_zero]
  have hd : (S.afterChoice T b s r).drop 3 = [] :=
    List.drop_of_length_le (S.afterChoice_length T b s r).le
  rw [hd, List.nil_append]

private theorem parseHeader_honest (a : Transcript) :
    S.parseHeader (r₁ := r₁) (S.firstTape T s r ++ (S.hashRead T s r ++ a)) =
      some (S.honestHeader T s r) := by
  rw [parseHeader, S.dropFirst T s r]
  simp [-List.ofFn_succ, hashRead, keyRead, honestHeader, digest, S.hashWidth]

private theorem checkedFirst_honest (a : Transcript) :
    S.checkedFirst T (S.firstTape T s r ++ a) (S.honestHeader T s r)
      (List.ofFn (S.sigma s) ++ T.firstEncode (S.firstData T s r)) =
        some (S.sigma s, S.firstData T s r) := by
  have htake :
      GraphWire.takeExact (input + 1) (List.ofFn (S.sigma s) ++ T.firstEncode (S.firstData T s r)) =
        some (List.ofFn (S.sigma s), T.firstEncode (S.firstData T s r)) := by
    simpa only [List.length_ofFn] using GraphWire.takeExact_append (List.ofFn (S.sigma s))
      (T.firstEncode (S.firstData T s r))
  obtain ⟨hw, hr, _, _⟩ := T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)
  change T.firstWire (T.firstProof (S.firstData T s r)) = S.firstTape T s r at hw
  change T.firstRoot (S.firstData T s r) = (S.honestTree T s r).first at hr
  have hf : T.firstProof (S.firstData T s r) = FirstTree.ofTree (S.honestTree T s r).tree :=
    T.firstProjection _
  have hv : (T.firstProof (S.firstData T s r)).verify H = true := by
    rw [hf]
    exact FirstTree.ofTree_verified (S.honestTree T s r).nodes
  have hi : (T.firstProof (S.firstData T s r)).index = List.ofFn (S.honestTree T s r).first := by
    rw [hf, FirstTree.ofTree_index]
    exact (S.honestTree T s r).firstIndex
  simp [-List.ofFn_succ, checkedFirst, htake, T.firstCodec, S.takeFirst T s r, hw, hv, hr,
    hi, honestHeader, firstMask, digest]

private theorem parseMasked_honest :
    S.parseMasked (List.ofFn (S.seed s) ++ [b.xor (H.bitHash (List.ofFn (S.seed s))
      (List.ofFn (S.sigma s)))]) = some (S.seed s, b.xor (H.bitHash (List.ofFn (S.seed s))
        (List.ofFn (S.sigma s)))) := by
  have h := GraphWire.takeExact_append (List.ofFn (S.seed s))
    [b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn (S.sigma s)))]
  rw [List.length_ofFn] at h
  simp [-List.ofFn_succ, parseMasked, h]

private theorem recordedFirst_honest (a : Transcript) :
    S.recordedFirst T (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) =
      if S.branch r then some (S.sigma s, S.firstData T s r) else none := by
  rw [recordedFirst]
  have hp : S.parseHeader (r₁ := r₁) (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) =
      some (S.honestHeader T s r) := by
    rw [afterChoice, List.append_assoc, S.parseHeader_honest T s r]
  rw [hp]
  cases hb : S.branch r
  · simp [honestHeader, hb]
  · simp only [honestHeader, hb, S.dropFirst T s r]
    change S.checkedFirst T (S.firstTape T s r ++ (S.afterChoice T b s r ++ a))
      (S.honestHeader T s r) (S.choiceWord T b s r) = _
    simp only [choiceWord, hb, ite_true]
    exact S.checkedFirst_honest T s r _

private def global := step (S.sendWire T b s) (S.replyWire T r)
private def firstStep := step (T.firstSend (S.senderTreeTape s)) (T.firstReply (S.receiverTreeTape r))
private def secondStep := step (T.secondSend (S.senderTreeTape s) (S.firstData T s r))
  (T.secondReply (S.receiverTreeTape r) (S.firstData T s r))

private theorem first_iterate (k : ℕ) (hk : k ≤ r₁) :
    (S.global T b s r)^[k] [] = (S.firstStep T s r)^[k] [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    let z := (S.firstStep T s r)^[k] []
    have hz : z.length < r₁ := (step_length _ _ k).trans_lt (by omega)
    change S.global T b s r z = S.firstStep T s r z
    simp [global, firstStep, step, sendWire, replyWire, hz]

private theorem key_step :
    S.global T b s r (S.firstTape T s r) = S.firstTape T s r ++ S.keyRead T s r := by
  obtain ⟨_, _, hr, _⟩ := T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)
  change T.firstPrivate (S.senderTreeTape s) (S.firstTape T s r) =
    (S.honestTree T s r).first at hr
  have ht : firstPart (r₁ := r₁) (S.firstTape T s r) = S.firstTape T s r :=
    List.take_of_length_le (S.firstTape_length T s r).le
  simp [-List.ofFn_succ, global, step, sendWire, replyWire, S.firstTape_length T s r, ht, hr,
    keyRead, firstMask]

private theorem hash_step :
    S.global T b s r (S.firstTape T s r ++ S.keyRead T s r) =
      S.firstTape T s r ++ S.hashRead T s r := by
  have hn : ¬ (S.firstTape T s r ++ S.keyRead T s r).length < r₁ := by
    simp [List.length_append, S.firstTape_length T s r, keyRead]
  have ht : (S.firstTape T s r ++ S.keyRead T s r).length - r₁ = 1 := S.timeFirst T s r _
  have hk : S.maskKey (r₁ := r₁) (S.firstTape T s r ++ S.keyRead T s r) =
      some (S.firstMask T s r, S.key r) := by
    rw [maskKey, S.dropFirst T s r]
    simp [-List.ofFn_succ, keyRead]
  simp only [global, step, sendWire, replyWire, ite_eq_right hn, ht, hk]
  simp [-List.ofFn_succ, hashRead, digest, S.hashWidth, List.append_assoc]

private theorem choice_step :
    S.global T b s r (S.firstTape T s r ++ S.hashRead T s r) =
      S.firstTape T s r ++ S.afterChoice T b s r := by
  have hn : ¬ (S.firstTape T s r ++ S.hashRead T s r).length < r₁ := by
    simp [List.length_append, S.firstTape_length T s r, hashRead, keyRead]
  have ht : (S.firstTape T s r ++ S.hashRead T s r).length - r₁ = 2 := S.timeFirst T s r _
  have hp : S.parseHeader (r₁ := r₁) (S.firstTape T s r ++ S.hashRead T s r) =
      some (S.honestHeader T s r) := by
    simpa only [List.append_nil] using S.parseHeader_honest T s r []
  obtain ⟨_, _, _, ho⟩ := T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)
  change T.firstOpen (S.senderTreeTape s) (S.firstTape T s r) =
    T.firstEncode (S.firstData T s r) at ho
  have hc := S.checkedFirst_honest T s r (S.hashRead T s r)
  simp only [global, step, sendWire, replyWire, ite_eq_right hn, ht, hp]
  cases hb : S.branch r
  · simp [-List.ofFn_succ, honestHeader, hb,
      S.parseMasked_honest b s, afterChoice, choiceWord, List.append_assoc]
  · simp only [Option.map_some, Option.getD_some, show (S.honestHeader T s r).second =
      S.branch r from rfl, hb, ite_true, S.takeFirst T s r, ho, hc]
    simp [afterChoice, choiceWord, hb, List.append_assoc]

private theorem phaseTwo_step (a : Transcript) (ha : a.length < r₂) (hb : S.branch r = true) :
    S.global T b s r (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) =
      S.firstTape T s r ++ (S.afterChoice T b s r ++ S.secondStep T s r a) := by
  have ht := S.afterChoice_time T b s r a
  have hd : (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length - r₁ = a.length + 3 := by omega
  have hn : ¬ (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length < r₁ := by omega
  simp only [global, secondStep, step, sendWire, replyWire, ite_eq_right hn, hd,
    S.recordedFirst_honest T b s r, hb, ite_true, Option.map_some, Option.getD_some,
    S.takeSecond T b s r, List.take_of_length_le ha.le, ha, List.append_assoc]

private theorem blank_step (a : Transcript) (hb : S.branch r = false) :
    S.global T b s r (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) =
      S.firstTape T s r ++ (S.afterChoice T b s r ++ (a ++ [([], [])])) := by
  have ht := S.afterChoice_time T b s r a
  have hd : (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length - r₁ = a.length + 3 := by omega
  have hn : ¬ (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length < r₁ := by omega
  simp only [global, step, sendWire, replyWire, ite_eq_right hn, hd,
    S.recordedFirst_honest T b s r, hb, Bool.false_eq_true, ite_false, Option.map_none,
    Option.getD_none, ite_self, List.append_assoc]

private theorem mask_step (hb : S.branch r = true) :
    S.global T b s r (S.firstTape T s r ++ (S.afterChoice T b s r ++ S.secondTape T s r)) =
      S.honestWire T b s r := by
  let a := S.secondTape T s r
  have ht := S.afterChoice_time T b s r a
  have hl : a.length = r₂ := S.secondTape_length T s r
  have hd : (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length - r₁ = r₂ + 3 := by omega
  have hn : ¬ (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length < r₁ := by omega
  obtain ⟨_, hm, _⟩ := T.honestSecond (S.senderTreeTape s) (S.receiverTreeTape r)
  change T.secondPrivate (S.senderTreeTape s) (S.firstData T s r) a = (S.honestTree T s r).second at hm
  change S.global T b s r (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) = _
  simp only [global, step, sendWire, replyWire, ite_eq_right hn, hd,
    S.recordedFirst_honest T b s r, hb, ite_true, Option.map_some, Option.getD_some,
    S.takeSecond T b s r, List.take_of_length_le hl.le, hm, lt_irrefl, ite_false,
    honestWire, finish, a, List.append_assoc]

private theorem second_iterate (hb : S.branch r = true) (k : ℕ) (hk : k ≤ r₂) :
    (S.global T b s r)^[k] (S.firstTape T s r ++ S.afterChoice T b s r) =
      S.firstTape T s r ++ (S.afterChoice T b s r ++ (S.secondStep T s r)^[k] []) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact S.phaseTwo_step T b s r _ ((step_length _ _ k).trans_lt (by omega)) hb

private theorem blank_iterate (hb : S.branch r = false) (k : ℕ) :
    (S.global T b s r)^[k] (S.firstTape T s r ++ S.afterChoice T b s r) =
      S.firstTape T s r ++ (S.afterChoice T b s r ++ List.replicate k ([], [])) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, S.blank_step T b s r _ hb, List.replicate_succ']

private theorem wire_honest :
    (S.global T b s r)^[rounds (r₁ := r₁) (r₂ := r₂)] [] = S.honestWire T b s r := by
  have h : (S.global T b s r)^[r₁ + 3] [] = S.firstTape T s r ++ S.afterChoice T b s r := by
    rw [Nat.add_comm, Function.iterate_add_apply, S.first_iterate T b s r r₁ le_rfl]
    change S.global T b s r (S.global T b s r (S.global T b s r (S.firstTape T s r))) = _
    rw [S.key_step T b s r, S.hash_step T b s r, S.choice_step T b s r]
  rw [show rounds (r₁ := r₁) (r₂ := r₂) = (r₂ + 1) + (r₁ + 3) by unfold rounds; omega,
    Function.iterate_add_apply, h]
  cases hb : S.branch r
  · simpa only [honestWire, finish, hb, Bool.false_eq_true, ite_false, List.append_assoc]
      using S.blank_iterate T b s r hb (r₂ + 1)
  · rw [Function.iterate_succ_apply', S.second_iterate T b s r hb r₂ le_rfl]
    exact S.mask_step T b s r hb

private theorem decode_honest :
    S.decode T (S.honestWire T b s r) (S.reveal T b s (S.honestWire T b s r)) =
      some ((S.honestCopy T s r).opening b) := by
  let a := S.finish T b s r
  let t := S.firstTape T s r ++ (S.afterChoice T b s r ++ a)
  have ht : S.honestWire T b s r = t := List.append_assoc _ _ _
  rw [ht]
  have hlen : t.length = rounds (r₁ := r₁) (r₂ := r₂) := by
    have ha : a.length = r₂ + 1 := by
      cases hb : S.branch r <;> simp [a, finish, hb, S.secondTape_length T s r]
    change (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).length = _
    rw [S.afterChoice_time T b s r, ha]
    unfold rounds
    omega
  have hp : S.parseHeader (r₁ := r₁) t = some (S.honestHeader T s r) := by
    change S.parseHeader (r₁ := r₁) (S.firstTape T s r ++ (S.afterChoice T b s r ++ a)) = _
    rw [afterChoice, List.append_assoc, S.parseHeader_honest T s r]
  have hw : (t.drop r₁).drop 2 = (S.choiceWord T b s r, [true]) :: a := by
    change ((S.firstTape T s r ++ (S.afterChoice T b s r ++ a)).drop r₁).drop 2 = _
    rw [S.dropFirst T s r]
    rfl
  have hf := S.recordedFirst_honest T b s r a
  have hs := S.takeSecond T b s r a
  change S.recordedFirst T t = _ at hf
  change secondPart (r₁ := r₁) (r₂ := r₂) t = _ at hs
  have hd : (S.honestHeader T s r).second = S.branch r := rfl
  cases hb : S.branch r
  · have hr : S.reveal T b s t = b :: List.ofFn (S.sigma s) := by
      simp [reveal, hp, hd, hb]
    have hm : S.parseMasked (S.choiceWord T b s r) =
        some (S.seed s, b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn (S.sigma s)))) := by
      simp only [choiceWord, hb, Bool.false_eq_true, ite_false]
      exact S.parseMasked_honest b s
    have ha : (a.all (fun p => p.1.isEmpty && p.2.isEmpty)) = true := by
      simp [a, finish, hb, List.all_replicate]
    rw [hr]
    simp [-List.ofFn_succ, decode, hlen, hp, hb, hw, hm, ha, honestCopy,
      HonestCopy.opening, honestHeader, digest]
  · have ha : a = S.secondTape T s r ++
        [(List.ofFn (maskBit (S.honestTree T s r).second b), [])] := by
      simp only [a, finish, hb, ite_true]
    have hpart : secondPart (r₁ := r₁) (r₂ := r₂) t = S.secondTape T s r := by
      rw [hs, ha, List.take_append_of_le_length (S.secondTape_length T s r).symm.le]
      exact List.take_of_length_le (S.secondTape_length T s r).le
    have hmask : a[r₂]? = some (List.ofFn (maskBit (S.honestTree T s r).second b), []) := by
      rw [ha, List.getElem?_append_right (S.secondTape_length T s r).le,
        S.secondTape_length T s r, Nat.sub_self]
      rfl
    obtain ⟨hwire, _, ho⟩ := T.honestSecond (S.senderTreeTape s) (S.receiverTreeTape r)
    change T.secondWire (S.honestTree T s r).tree = S.secondTape T s r at hwire
    change T.secondOpen (S.senderTreeTape s) (S.firstData T s r) (S.secondTape T s r) =
      T.secondEncode (S.honestTree T s r).tree at ho
    have hr : S.reveal T b s t = b :: T.secondEncode (S.honestTree T s r).tree := by
      simp only [reveal, hp, hd, hb, ite_true, hf, Option.bind_some, Option.map_some,
        Option.getD_some, hpart, ho]
    have hc : S.checkedFirst T t (S.honestHeader T s r) (S.choiceWord T b s r) =
        some (S.sigma s, S.firstData T s r) := by
      simp only [choiceWord, hb, ite_true]
      exact S.checkedFirst_honest T s r _
    have hsCodec : T.secondDecode (S.firstData T s r)
        (T.secondEncode (S.honestTree T s r).tree) = some (S.honestTree T s r).tree :=
      T.secondCodec _
    have h₁ := (S.honestTree T s r).firstIndex
    have h₂ := (S.honestTree T s r).secondIndex
    have hv := (S.honestTree T s r).nodes.verify
    have hroot : T.firstRoot (S.firstData T s r) = (S.honestTree T s r).first :=
      (T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)).2.1
    simp only [honestHeader, firstMask, digest, hb] at hc
    rw [hr]
    simp [-List.ofFn_succ, decode, hlen, hp, hb, hw, hc, hmask, hsCodec, hpart, hwire,
      h₁, h₂, hv, hroot, honestCopy, HonestCopy.opening, honestHeader, firstMask, digest]
    rfl

def copyCode : CopyCode H input (rounds (r₁ := r₁) (r₂ := r₂))
    (S.senderCoins sender) (S.receiverCoins receiver) where
  send := S.sendWire T
  reply := S.replyWire T
  reveal := S.reveal T
  decode := S.decode T
  honest _ := S.honestCopy T
  decodeHonest b s r := by
    change S.decode T ((S.global T b s r)^[rounds (r₁ := r₁) (r₂ := r₂)] [])
      (S.reveal T b s ((S.global T b s r)^[rounds (r₁ := r₁) (r₂ := r₂)] [])) = _
    rw [S.wire_honest T b s r]
    exact S.decode_honest T b s r

/-- The honest chronological copy consists of the two authenticated tree
wires and the public envelope. A branch-one tail has only blank exchanges. -/
theorem copy_transcript_parts :
    let tape := T.honest (S.senderTreeTape s) (S.receiverTreeTape r)
    let first := T.firstFromTree tape.tree
    (S.copyCode T).transcript b s r =
      T.firstWire (T.firstProof first) ++
        [(List.ofFn (maskString tape.first (S.sigma s)), List.ofFn (S.key r)),
          (H.targetHash (List.ofFn (S.key r)) (List.ofFn (S.sigma s)), [S.branch r]),
          ((if S.branch r then List.ofFn (S.sigma s) ++ T.firstEncode first
            else List.ofFn (S.seed s) ++ [b.xor (H.bitHash (List.ofFn (S.seed s)) (List.ofFn (S.sigma s)))]), [true])] ++
        (if S.branch r then T.secondWire tape.tree ++ [(List.ofFn (maskBit tape.second b), [])]
          else List.replicate (r₂+1) ([],[])) := by
  change (S.global T b s r)^[rounds (r₁ := r₁) (r₂ := r₂)] [] = _
  rw [S.wire_honest T b s r]
  have first : S.firstTape T s r = T.firstWire (T.firstProof (S.firstData T s r)) :=
    (T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)).1.symm
  have second : S.secondTape T s r = T.secondWire (S.honestTree T s r).tree :=
    (T.honestSecond (S.senderTreeTape s) (S.receiverTreeTape r)).1.symm
  simp only [honestWire, first, second, afterChoice, hashRead, keyRead, firstMask, digest, choiceWord, finish,
    List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- The public gate before the first-opening acknowledgment accepts the
honest first opening against the exact earlier key, digest and tree wire. -/
theorem copy_first_opening_gate :
    let tape := T.honest (S.senderTreeTape s) (S.receiverTreeTape r)
    let f := T.firstFromTree tape.tree
    let prior := T.firstWire (T.firstProof f) ++
      [(List.ofFn (maskString tape.first (S.sigma s)),List.ofFn (S.key r)),
        (H.targetHash (List.ofFn (S.key r)) (List.ofFn (S.sigma s)),[S.branch r])]
    (S.parseHeader (r₁ := r₁) prior).isSome = true ∧
      ((S.parseHeader (r₁ := r₁) prior).bind fun head =>
        S.checkedFirst T prior head (List.ofFn (S.sigma s) ++ T.firstEncode f)).isSome = true := by
  have h := (T.honestFirst (S.senderTreeTape s) (S.receiverTreeTape r)).1
  change T.firstWire (T.firstProof (S.firstData T s r)) = S.firstTape T s r at h
  dsimp only
  change let t := T.firstWire (T.firstProof (S.firstData T s r)) ++ S.hashRead T s r
    (S.parseHeader (r₁ := r₁) t).isSome = true ∧
      ((S.parseHeader (r₁ := r₁) t).bind fun head =>
        S.checkedFirst T t head (List.ofFn (S.sigma s) ++ T.firstEncode (S.firstData T s r))).isSome = true
  rw [h]
  dsimp only
  have parse := S.parseHeader_honest T s r []
  simp only [List.append_nil] at parse
  rw [parse]
  simp only [Option.isSome_some, true_and, Option.bind_some, S.checkedFirst_honest T s r (S.hashRead T s r)]

/-- After the branch response, both parties use blank padding unless the
recorded first opening still passes verification. -/
theorem second_disabled (t : Transcript) (m : Message) (late : r₁ + 3 ≤ t.length)
    (unverified : S.recordedFirst T t = none) :
    (S.copyCode T).send b s t = [] ∧ (S.copyCode T).reply r t m = [] := by
  have hn : ¬ t.length < r₁ := by omega
  have ht : t.length - r₁ = (t.length - (r₁ + 3)) + 3 := by omega
  simp only [copyCode, sendWire, replyWire, ite_eq_right hn, ht, unverified,
    Option.map_none, Option.getD_none, ite_self, and_self]

/-- A malformed mask or key is padded at the hash exchange. Under the
fixed-length wire interface the empty reply replaces the branch bit. -/
theorem malformed_key_padding (t : Transcript) (m : Message) (atHash : t.length = r₁ + 1)
    (bad : S.maskKey (r₁ := r₁) t = none) :
    (S.copyCode T).send b s t = [] ∧ (S.copyCode T).reply r t m = [] := by
  have hn : ¬ t.length < r₁ := by omega
  have ht : t.length - r₁ = 1 := by omega
  simp [copyCode, sendWire, replyWire, hn, ht, bad]

/-- Once the branch header fails to parse, the scheduled exchanges send
only padding and the opening decoder rejects every witness. -/
theorem malformed_header_padding (t : Transcript) (m : Message) (late : r₁ + 2 ≤ t.length)
    (bad : S.parseHeader (r₁ := r₁) t = none) :
    (S.copyCode T).send b s t = [] ∧ (S.copyCode T).reply r t m = [] := by
  by_cases h : t.length = r₁ + 2
  · have hn : ¬ t.length < r₁ := by omega
    have ht : t.length - r₁ = 2 := by omega
    simp [copyCode, sendWire, replyWire, hn, ht, bad]
  · exact S.second_disabled T b s r t m (by omega) (by simp [recordedFirst, bad])

theorem malformed_header_rejects (t : Transcript) (w : Message)
    (bad : S.parseHeader (r₁ := r₁) t = none) : (S.copyCode T).decode t w = none := by
  by_cases h : t.length = rounds (r₁ := r₁) (r₂ := r₂) <;> simp [copyCode, decode, h, bad]

end Honest

/-- The second root mask read from the public transcript, independent of
    which final witness is supplied. -/
def recordedSecondMask (t : Transcript) : Option (Bits (input + 1)) := do
  let (mask, ack) ← ((t.drop r₁).drop 2).tail[r₂]?
  if ack = [] then InteractiveHashing.decodeBits (input + 1) mask else none

def recordedBranch1Mask (t : Transcript) : Option (Bits S.seedWidth × Bool) :=
  match (t.drop r₁).drop 2 with
  | (word, [true]) :: _ => S.parseMasked word
  | _ => none

theorem decodeBits_word {n : ℕ} {w : Message} {a : Bits n}
    (h : InteractiveHashing.decodeBits n w = some a) : w = List.ofFn a := by
  unfold InteractiveHashing.decodeBits at h
  split at h
  · rename_i hn
    subst n
    injection h with h
    subst a
    exact (List.ofFn_get w).symm
  · contradiction

theorem checkedFirst_fields {t : Transcript} {head : Header input S.keyWidth} {word : Message}
    {σ : Bits (input + 1)} {f : T.First}
    (accepted : S.checkedFirst T t head word = some (σ,f)) :
    T.firstWire (T.firstProof f) = firstPart (r₁ := r₁) t ∧
      (T.firstProof f).verify H = true ∧ (T.firstProof f).index = List.ofFn (T.firstRoot f) ∧
      maskString (T.firstRoot f) σ = head.mask ∧ H.targetHash (List.ofFn head.key) (List.ofFn σ) = head.hash := by
  cases ht : GraphWire.takeExact (input + 1) word with
  | none => simp [checkedFirst, ht] at accepted
  | some pair =>
    obtain ⟨sigmaWord, firstWord⟩ := pair
    cases hs : InteractiveHashing.decodeBits (input + 1) sigmaWord with
    | none => simp [checkedFirst, ht, hs] at accepted
    | some sigma =>
      cases hf : T.firstDecode firstWord with
      | none => simp [checkedFirst, ht, hs, hf] at accepted
      | some first =>
        simp [-List.ofFn_succ, checkedFirst, ht, hs, hf] at accepted
        obtain ⟨checks, rfl, rfl⟩ := accepted
        obtain ⟨⟨⟨⟨⟨_, wire⟩, valid⟩, index⟩, mask⟩, hash⟩ := checks
        exact ⟨wire, valid, by simpa using index, mask, by simpa using hash⟩

theorem recordedFirst_fields {t : Transcript} {σ : Bits (input + 1)} {f : T.First}
    (accepted : S.recordedFirst T t = some (σ,f)) :
    ∃ head : Header input S.keyWidth,
      S.parseHeader (r₁ := r₁) t = some head ∧ head.second = true ∧
      T.firstWire (T.firstProof f) = firstPart (r₁ := r₁) t ∧
      (T.firstProof f).verify H = true ∧ (T.firstProof f).index = List.ofFn (T.firstRoot f) ∧
      maskString (T.firstRoot f) σ = head.mask ∧ H.targetHash (List.ofFn head.key) (List.ofFn σ) = head.hash := by
  cases hh : S.parseHeader (r₁ := r₁) t with
  | none => simp [recordedFirst, hh] at accepted
  | some head =>
    cases hb : head.second
    · simp [recordedFirst, hh, hb] at accepted
    · cases hdr : (t.drop r₁).drop 2 with
      | nil => simp [recordedFirst, hh, hdr] at accepted
      | cons pair rest =>
        obtain ⟨word, ack⟩ := pair
        rcases ack with _ | ⟨a, _ | ⟨a', ack⟩⟩
        · simp [recordedFirst, hh, hdr] at accepted
        · cases a
          · simp [recordedFirst, hh, hdr] at accepted
          · have h := S.checkedFirst_fields T (show S.checkedFirst T t head word = some (σ,f) by
                simpa [recordedFirst, hh, hb, hdr] using accepted)
            exact ⟨head,rfl,hb,h⟩
        · simp [recordedFirst, hh, hdr] at accepted

private theorem decoded_header {t : Transcript} {w : Message} {c : Copy input}
    (accepted : S.decode T t w = some c) :
    ∃ head bit tail word rest, t.length = rounds (r₁ := r₁) (r₂ := r₂) ∧
      S.parseHeader (r₁ := r₁) t = some head ∧ w = bit :: tail ∧
      (t.drop r₁).drop 2 = (word, [true]) :: rest := by
  by_cases len : t.length = rounds (r₁ := r₁) (r₂ := r₂)
  · cases hh : S.parseHeader (r₁ := r₁) t with
    | none => simp [decode, len, hh] at accepted
    | some head =>
      cases w with
      | nil => simp [decode, len, hh] at accepted
      | cons bit tail =>
        cases hdr : (t.drop r₁).drop 2 with
        | nil => simp [decode, len, hh, hdr] at accepted
        | cons pair rest =>
          obtain ⟨word, ack⟩ := pair
          rcases ack with _ | ⟨a, _ | ⟨a', ack⟩⟩
          · simp [decode, len, hh, hdr] at accepted
          · cases a
            · simp [decode, len, hh, hdr] at accepted
            · exact ⟨head,bit,tail,word,rest,len,rfl,rfl,rfl⟩
          · simp [decode, len, hh, hdr] at accepted
  · simp [decode, len] at accepted

/-- A successful branch-1 witness uses a key, announced digest, seed and bit
    mask fixed by the transcript. The two checks depend on its revealed word. -/
theorem decoded_branch1 {t : Transcript} {w : Message} {b p : Bool} {key seed digest : Message}
    {σ : Bits (input + 1)}
    (accepted : (S.copyCode T).decode t w = some (.branch1 b key seed σ digest p)) :
    ∃ head parsedSeed, S.parseHeader (r₁ := r₁) t = some head ∧ head.second = false ∧
      key = List.ofFn head.key ∧ digest = head.hash ∧
      S.recordedBranch1Mask (r₁ := r₁) t = some (parsedSeed,p) ∧ seed = List.ofFn parsedSeed ∧
      H.targetHash key (List.ofFn σ) = digest ∧ xor b (H.bitHash seed (List.ofFn σ)) = p := by
  change S.decode T t w = _ at accepted
  obtain ⟨head,bit,tail,word,rest,len,hh,rfl,hdr⟩ := S.decoded_header T accepted
  cases hb : head.second
  · by_cases hr : rest.all (fun p => p.1.isEmpty && p.2.isEmpty) = true
    · cases hm : S.parseMasked word with
      | none => simp [decode, len, hh, hdr, hb, hr, hm] at accepted
      | some pair =>
        obtain ⟨parsedSeed,mask⟩ := pair
        cases hs : InteractiveHashing.decodeBits (input + 1) tail with
        | none => simp [decode, len, hh, hdr, hb, hr, hm, hs] at accepted
        | some revealed =>
          simp [-List.ofFn_succ, decode, len, hh, hdr, hb, hr, hm, hs] at accepted
          obtain ⟨checks,rfl,rfl,rfl,rfl,rfl,rfl⟩ := accepted
          exact ⟨head, parsedSeed, hh, hb, rfl, rfl, by simp [recordedBranch1Mask, hdr, hm], rfl, checks⟩
    · simp [decode, len, hh, hdr, hb, Bool.eq_false_iff.mpr hr] at accepted
  · cases hf : S.checkedFirst T t head word <;> simp [decode, len, hh, hdr, hb, hf] at accepted
    rename_i data
    obtain ⟨fst,proof⟩ := data
    cases hw : rest[r₂]? <;> simp [hw] at accepted
    rename_i pair
    obtain ⟨maskWord,ack⟩ := pair
    by_cases ha : ack = []
    · cases hm : InteractiveHashing.decodeBits (input + 1) maskWord <;> simp [ha, hm] at accepted
      rename_i mask
      cases ht : T.secondDecode proof tail <;> simp [ht] at accepted
      rename_i tree
      cases hi : InteractiveHashing.decodeBits (input + 1) tree.secondIndex <;> simp [hi] at accepted
    · simp [ha] at accepted

theorem decoded_branch1_public_eq {t : Transcript} {w w' : Message} {b b' p p' : Bool}
    {key key' seed seed' digest digest' : Message} {σ σ' : Bits (input + 1)}
    (one : (S.copyCode T).decode t w = some (.branch1 b key seed σ digest p))
    (two : (S.copyCode T).decode t w' = some (.branch1 b' key' seed' σ' digest' p')) :
    key = key' ∧ seed = seed' ∧ digest = digest' ∧ p = p' := by
  obtain ⟨h,s,hh,_,hk,hd,hm,hs,_,_⟩ := S.decoded_branch1 T one
  obtain ⟨h',s',hh',_,hk',hd',hm',hs',_,_⟩ := S.decoded_branch1 T two
  have heq : h = h' := Option.some.inj (hh.symm.trans hh')
  have pair := Option.some.inj (hm.symm.trans hm')
  subst h'
  exact ⟨hk.trans hk'.symm, hs.trans ((congrArg List.ofFn (congrArg Prod.fst pair)).trans hs'.symm),
    hd.trans hd'.symm, congrArg Prod.snd pair⟩

/-- Every accepted branch-2 wire witness has the previously recorded first
    opening, native recursive checks, and the one public second mask. -/
theorem decoded_branch2 {t : Transcript} {w : Message} {b : Bool} {key digest : Message}
    {σ d₁ d₂ p₁ p₂ : Bits (input + 1)} {tree : Tree}
    (accepted : (S.copyCode T).decode t w = some (.branch2 b key σ d₁ d₂ p₁ p₂ digest tree)) :
    (∃ f, S.recordedFirst T t = some (σ,f) ∧ T.firstProof f = FirstTree.ofTree tree) ∧
      T.secondWire tree = secondPart (r₁ := r₁) (r₂ := r₂) t ∧
      tree.firstIndex = List.ofFn d₁ ∧ tree.secondIndex = List.ofFn d₂ ∧
      recordedSecondMask (input := input) (r₁ := r₁) (r₂ := r₂) t = some p₂ ∧
      maskBit d₂ b = p₂ ∧ tree.verify H = true := by
  change S.decode T t w = _ at accepted
  obtain ⟨head,bit,tail,word,rest,len,hh,rfl,hdr⟩ := S.decoded_header T accepted
  cases hb : head.second
  · by_cases hr : rest.all (fun p => p.1.isEmpty && p.2.isEmpty) = true
    · cases hm : S.parseMasked word <;> simp [decode, len, hh, hdr, hb, hr, hm] at accepted
      rename_i pair
      obtain ⟨seed,mask⟩ := pair
      cases hd : InteractiveHashing.decodeBits (input + 1) tail <;> simp [hd] at accepted
    · simp [decode, len, hh, hdr, hb, Bool.eq_false_iff.mpr hr] at accepted
  · cases hf : S.checkedFirst T t head word <;> simp [decode, len, hh, hdr, hb, hf] at accepted
    rename_i data
    obtain ⟨fst,proof⟩ := data
    cases hw : rest[r₂]? <;> simp [hw] at accepted
    rename_i pair
    obtain ⟨maskWord,ack⟩ := pair
    by_cases ha : ack = []
    · cases hm : InteractiveHashing.decodeBits (input + 1) maskWord <;> simp [ha, hm] at accepted
      rename_i mask
      cases ht : T.secondDecode proof tail <;> simp [ht] at accepted
      rename_i second
      cases hi : InteractiveHashing.decodeBits (input + 1) second.secondIndex <;>
        simp [-List.ofFn_succ, hi] at accepted
      rename_i index
      obtain ⟨⟨⟨⟨⟨⟨_, firstCodec⟩, wire⟩, roots⟩, maskCheck⟩, verified⟩,
        rfl,rfl,rfl,rootBit,rfl,rfl,rfl,rfl,rfl⟩ := accepted
      have proofEq : T.firstFromTree second = proof := by
        have same := congrArg T.firstDecode firstCodec
        simpa only [T.firstCodec, Option.some.injEq] using same
      have rootWord : second.firstIndex = List.ofFn (T.firstRoot proof) := by simpa using roots
      have maskWordEq : List.ofFn (maskBit index bit) = maskWord := by simpa using maskCheck
      refine ⟨⟨proof, ?_, ?_⟩, wire, rootWord.trans (congrArg List.ofFn rootBit), decodeBits_word hi, ?_, ?_, verified⟩
      · simp [recordedFirst, hh, hb, hdr, hf]
      · rw [← proofEq, T.firstProjection]
      · simp [recordedSecondMask, hdr, hw, ha, hm]
      · exact List.ofFn_injective (maskWordEq.trans (decodeBits_word hm))
    · simp [ha] at accepted

end CopySetup

/-- Fix the public threshold and repetition schedule before selecting the
local tree implementations. The two-phase envelope supplies every copy. -/
structure Schedule where
  primitives : ℕ → Primitives
  normal : ℕ → Bool
  inputPred : ℕ → ℕ
  componentsPred : ℕ → ℕ
  repetitionsPred : ℕ → ℕ
  firstRounds : ℕ → ℕ
  secondRounds : ℕ → ℕ
  treeSender : ℕ → ℕ
  treeReceiver : ℕ → ℕ
  setup : (n : ℕ) → CopySetup (primitives n) (inputPred n)
  tree : (n : ℕ) → Fin (componentsPred n + 1) → Fin (repetitionsPred n + 1) →
    TreeCode (primitives n) (inputPred n) (firstRounds n) (secondRounds n)
      (treeSender n) (treeReceiver n)

def Schedule.copies (A : Schedule) : Copies where
  primitives := A.primitives
  normal := A.normal
  inputPred := A.inputPred
  componentsPred := A.componentsPred
  repetitionsPred := A.repetitionsPred
  roundsPred n := A.firstRounds n + 3 + A.secondRounds n
  senderWidth n := (A.setup n).senderCoins (A.treeSender n)
  receiverWidth n := (A.setup n).receiverCoins (A.treeReceiver n)
  code n i j := (A.setup n).copyCode (A.tree n i j)

end OwfCommit.TwoPhaseCommitment
