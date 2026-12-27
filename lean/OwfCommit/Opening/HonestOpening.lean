import OwfCommit.Model.CommitmentGames

/-! Correctness of the public opening checks in Construction 4.1 and their
repetition/XOR composition. The interface at the end relates the typed data
to a protocol's actual byte-level transcript, opening and verifier. -/

namespace OwfCommit.HonestOpening

/-- The OWF, the hash used at a node, the transcript-defined IH map, the
    keyed target-collision hash and the one-bit hash, at a fixed length. -/
structure Primitives where
  image : Message → Message
  nodeHash : ℕ → Message → Message → Message
  ihLabel : Transcript → Message → Message
  targetHash : Message → Message → Message
  bitHash : Message → Message → Bool

structure NodeRecord where
  transcript : Transcript
  index : Message
  seed : Message
  hashLength : ℕ

def labelMatches (H : Primitives) (p : NodeRecord) (input : Message) : Bool :=
  H.ihLabel p.transcript p.index == p.seed ++ H.nodeHash p.hashLength p.seed input

/-- A branch-2 record contains the first opening already checked during
    commit and the second opening supplied at reveal. Both refer to one tree. -/
inductive Tree where
  | leaf (first second : NodeRecord) (y x : Message)
  | parent (first second : NodeRecord) (arity : ℕ) (child : Fin arity → Tree)

def Tree.firstIndex : Tree → Message
  | .leaf p _ _ _ | .parent p _ _ _ => p.index

def Tree.secondIndex : Tree → Message
  | .leaf _ p _ _ | .parent _ p _ _ => p.index

def childInput {m : ℕ} (index : Tree → Message) (child : Fin m → Tree) : Message :=
  (List.ofFn (fun i => index (child i))).flatten

def Tree.verify (H : Primitives) : Tree → Bool
  | .leaf p q y x =>
    labelMatches H p y && labelMatches H q x && (H.image x == y)
  | .parent p q _ child =>
    labelMatches H p (childInput Tree.firstIndex child) &&
    labelMatches H q (childInput Tree.secondIndex child) &&
    (List.ofFn fun i => (child i).verify H).all id

/-- Honest IH correctness is required locally at each node. At a leaf the
    revealed first-phase value is computed from the supplied preimage. -/
inductive LocalEquations (H : Primitives) : Tree → Prop where
  | leaf (p q : NodeRecord) (x : Message)
      (first : labelMatches H p (H.image x) = true)
      (second : labelMatches H q x = true) :
      LocalEquations H (.leaf p q (H.image x) x)
  | parent (p q : NodeRecord) {arity : ℕ} (child : Fin arity → Tree)
      (first : labelMatches H p (childInput Tree.firstIndex child) = true)
      (second : labelMatches H q (childInput Tree.secondIndex child) = true)
      (children : ∀ i, LocalEquations H (child i)) :
      LocalEquations H (.parent p q arity child)

theorem LocalEquations.verify {H : Primitives} {t : Tree} (h : LocalEquations H t) :
    t.verify H = true := by
  induction h with
  | leaf p q x h₁ h₂ => simp [Tree.verify, h₁, h₂]
  | parent p q child h₁ h₂ _ ih => simp [Tree.verify, h₁, h₂, ih]

def maskString {n : ℕ} (d σ : Bits n) : Bits n := fun i => xor (d i) (σ i)

def maskBit {n : ℕ} (d : Bits (n + 1)) (b : Bool) : Bits (n + 1) :=
  fun i => xor (d i) (if i.val = 0 then b else false)

/-- Public records and opening, together, for one repetition. -/
inductive Copy (n : ℕ) where
  | branch1 (bit : Bool) (key seed : Message) (σ : Bits (n + 1))
      (y : Message) (mask : Bool)
  | branch2 (bit : Bool) (key : Message) (σ d₁ d₂ p₁ p₂ : Bits (n + 1))
      (y : Message) (tree : Tree)

def Copy.bit {n : ℕ} : Copy n → Bool
  | .branch1 b .. | .branch2 b .. => b

def Copy.verify {n : ℕ} (H : Primitives) : Copy n → Bool
  | .branch1 b k seed σ y p =>
    (H.targetHash k (List.ofFn σ) == y) && (xor b (H.bitHash seed (List.ofFn σ)) == p)
  | .branch2 b k σ d₁ d₂ p₁ p₂ y t =>
    (H.targetHash k (List.ofFn σ) == y) &&
    (t.firstIndex == List.ofFn d₁) && (t.secondIndex == List.ofFn d₂) &&
    (decide (maskString d₁ σ = p₁)) && (decide (maskBit d₂ b = p₂)) && t.verify H

/-- Inputs of an honest copy. The outer masks and announced hash are computed
    below. The IH and root-index equations come from the native protocol. -/
inductive HonestCopy (H : Primitives) (n : ℕ) where
  | branch1 (key seed : Message) (σ : Bits (n + 1))
  | branch2 (key : Message) (σ d₁ d₂ : Bits (n + 1)) (t : Tree)
      (roots₁ : t.firstIndex = List.ofFn d₁) (roots₂ : t.secondIndex = List.ofFn d₂)
      (nodes : LocalEquations H t)

def HonestCopy.opening {H : Primitives} {n : ℕ} (b : Bool) : HonestCopy H n → Copy n
  | .branch1 k seed σ =>
    .branch1 b k seed σ (H.targetHash k (List.ofFn σ)) (xor b (H.bitHash seed (List.ofFn σ)))
  | .branch2 k σ d₁ d₂ t _ _ _ =>
    .branch2 b k σ d₁ d₂ (maskString d₁ σ) (maskBit d₂ b) (H.targetHash k (List.ofFn σ)) t

theorem HonestCopy.agrees {H : Primitives} {n : ℕ} (b) (c : HonestCopy H n) :
    (c.opening b).bit = b ∧ (c.opening b).verify H = true := by
  cases c with
  | branch1 => simp [opening, Copy.bit, Copy.verify]
  | branch2 k σ d₁ d₂ t h₁ h₂ nodes =>
    simp [opening, Copy.bit, Copy.verify, h₁, h₂, nodes.verify]

def parity (shares : List Bool) : Bool := shares.foldr xor false

/-- Sample all shares except the first, then determine the first by parity. -/
def honestShares {g : ℕ} (b : Bool) (other : Fin g → Bool) : Fin (g+1) → Bool :=
  Fin.cases (xor b (parity (List.ofFn other))) other

theorem honestShares_parity {g : ℕ} (b : Bool) (other : Fin g → Bool) :
    parity (List.ofFn (honestShares b other)) = b := by
  rw [List.ofFn_succ]
  simp [honestShares, parity]

/-- The normal protocol has g+1 components and s+1 repetitions per share.
    The finite exceptional lengths use the direct bit recorded at commit. -/
inductive Opening (n g s : ℕ) : Bool → Type where
  | direct (sent : Bool) : Opening n g s false
  | shared (shares : Fin (g+1) → Bool)
      (copies : Fin (g+1) → Fin (s+1) → Copy n) : Opening n g s true

def Opening.verify {n g s : ℕ} {normal : Bool} (H : Primitives) (b : Bool) :
    Opening n g s normal → Bool
  | .direct sent => sent == b
  | .shared shares copies =>
    (parity (List.ofFn shares) == b) &&
    decide (∀ i j, (copies i j).bit = shares i ∧ (copies i j).verify H = true)

inductive HonestRun (H : Primitives) (n g s : ℕ) : Bool → Type where
  | direct : HonestRun H n g s false
  | shared (other : Fin g → Bool)
      (copies : Fin (g+1) → Fin (s+1) → HonestCopy H n) : HonestRun H n g s true

def HonestRun.opening {H : Primitives} {n g s : ℕ} {normal : Bool} (b : Bool) :
    HonestRun H n g s normal → Opening n g s normal
  | .direct => .direct b
  | .shared other copies =>
    .shared (honestShares b other) (fun i j => (copies i j).opening (honestShares b other i))

theorem HonestRun.verify {H : Primitives} {n g s : ℕ} {normal : Bool} (b : Bool)
    (run : HonestRun H n g s normal) : (run.opening b).verify H b = true := by
  cases run with
  | direct => simp [opening, Opening.verify]
  | shared other copies =>
    simp only [opening, Opening.verify, honestShares_parity, beq_self_eq_true,
      Bool.true_and, decide_eq_true_eq]
    exact fun i j => (copies i j).agrees _

end OwfCommit.HonestOpening

namespace OwfCommit

open HonestOpening

/-- Interface between wire encoding and the typed protocol. The decoder reads
    both the transcript and opening. It may reject malformed data. For honest
    tapes it must decode to the run built from the native node equations.
    The separate verifier agreement is required on *all* inputs. -/
structure HonestOpeningRealization (P : BitProtocol) where
  primitives : ℕ → Primitives
  normal : ℕ → Bool
  /-- One less than the TCR input length on the normal branch. -/
  inputPred : ℕ → ℕ
  /-- One less than the number of threshold choices. -/
  componentsPred : ℕ → ℕ
  /-- One less than the number of repetitions of each share. -/
  repetitionsPred : ℕ → ℕ
  decode : (n : ℕ) → Transcript → Message →
    Option (Opening (inputPred n) (componentsPred n) (repetitionsPred n) (normal n))
  honest : (n : ℕ) → Bool → Bits (P.senderCoins n) → Bits (P.receiverCoins n) →
    HonestRun (primitives n) (inputPred n) (componentsPred n) (repetitionsPred n) (normal n)
  verifyWire : ∀ n t b w, P.verify n t b w =
    ((decode n t w).map (fun data => data.verify (primitives n) b)).getD false
  decodeHonest : ∀ n b s r, let t := P.honestTranscript n b s r
    decode n t (P.openBit n b s t) = some ((honest n b s r).opening b)

theorem HonestOpeningRealization.perfectlyCorrect {P : BitProtocol} (h : HonestOpeningRealization P) :
    PerfectlyCorrect P := by
  intro n b s r
  dsimp only
  rw [h.verifyWire, h.decodeHonest]
  exact (h.honest n b s r).verify b

end OwfCommit
