import OwfCommit.Opening.HonestOpening

/-!
# Triangular interactive hashing

For `m` receiver challenges and `k` free coordinates the label has length
`k + m`. Coordinates are read in increasing order. At round `i` the full
challenge has `i` leading zeroes, its pivot is one, and its suffix is supplied
by the receiver. The sender answers with the binary inner product.
-/

namespace OwfCommit.InteractiveHashing

/-- Each receiver tape entry is the freely chosen suffix after its pivot. -/
def Rows : ℕ → ℕ → Type
  | 0, _ => Unit
  | m + 1, k => Bits (k + m) × Rows m k

/-- The completed receiver challenges and their sender response bits. -/
def PublicTranscript : ℕ → ℕ → Type
  | 0, _ => Unit
  | m + 1, k => (Bits (k + m) × Bool) × PublicTranscript m k

abbrev cons {n : ℕ} (x : Bool) (xs : Bits n) : Bits (n + 1) := Fin.cons x xs

/-- Binary inner product, scanning the coordinates in increasing order. -/
def innerProduct : {n : ℕ} → Bits n → Bits n → Bool
  | 0, _, _ => false
  | _ + 1, u, v => xor (u 0 && v 0) (innerProduct (Fin.tail u) (Fin.tail v))

/-- The sender's private output is the last `k` bits of the original label. -/
def privateIndex : {m k : ℕ} → Bits (k + m) → Bits k
  | 0, _, y => y
  | _ + 1, _, y => privateIndex (Fin.tail y)

/-- Run the sender on valid triangular receiver rows. The discarded label
prefix has the same length as the zeros before the current pivot. -/
def honestTranscript : {m k : ℕ} → Rows m k → Bits (k + m) → PublicTranscript m k
  | 0, _, _, _ => ()
  | _ + 1, _, (h, rest), y =>
    ((h, innerProduct (cons true h) y), honestTranscript rest (Fin.tail y))

/-- Back-substitution, processing each row once from the last pivot to the first. -/
def lookup : {m k : ℕ} → PublicTranscript m k → Bits k → Bits (k + m)
  | 0, _, _, z => z
  | _ + 1, _, ((h, c), rest), z =>
    let suffix := lookup rest z
    cons (xor c (innerProduct h suffix)) suffix

theorem privateIndex_lookup {m k : ℕ} (t : PublicTranscript m k) (z : Bits k) :
    privateIndex (m := m) (lookup t z) = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Bits (k + m) × Bool) × PublicTranscript m k at t
    obtain ⟨⟨h, c⟩, t⟩ := t
    change privateIndex (m := m) (Fin.tail (cons (xor c (innerProduct h (lookup t z)))
      (lookup t z))) = z
    rw [Fin.tail_cons]
    exact ih t

/-- Distinct private indices always reconstruct distinct full labels. -/
theorem lookup_injective {m k : ℕ} (t : PublicTranscript m k) :
    Function.Injective (lookup t) := by
  intro x y h
  simpa only [privateIndex_lookup] using congrArg (privateIndex (m := m) (k := k)) h

/-- Honest lookup recovers the original full label for every valid row tape. -/
theorem lookup_honest {m k : ℕ} (rows : Rows m k) (y : Bits (k + m)) :
    lookup (honestTranscript rows y) (privateIndex (m := m) y) = y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Bits (k + m) × Rows m k at rows
    obtain ⟨h, rows⟩ := rows
    change cons
      (xor (innerProduct (cons true h) y)
        (innerProduct h (lookup (honestTranscript rows (Fin.tail y))
          (privateIndex (m := m) (Fin.tail y)))))
      (lookup (honestTranscript rows (Fin.tail y)) (privateIndex (m := m) (Fin.tail y))) = y
    rw [ih]
    simp [innerProduct]

def challenges : {m k : ℕ} → PublicTranscript m k → Rows m k
  | 0, _, _ => ()
  | _ + 1, _, ((h, _), rest) => (h, challenges rest)

def responses : {m k : ℕ} → PublicTranscript m k → Bits m
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, ((_, c), rest) => cons c (responses rest)

def withResponses : {m k : ℕ} → Rows m k → Bits m → PublicTranscript m k
  | 0, _, _, _ => ()
  | _ + 1, _, (h, rows), c => ((h, c 0), withResponses rows (Fin.tail c))

theorem withResponses_challenges_responses {m k : ℕ} (t : PublicTranscript m k) :
    withResponses (challenges t) (responses t) = t := by
  induction m with
  | zero => cases t; rfl
  | succ m ih =>
    change (Bits (k + m) × Bool) × PublicTranscript m k at t
    obtain ⟨⟨h, c⟩, t⟩ := t
    change ((h, cons c (responses t) 0),
      withResponses (challenges t) (Fin.tail (cons c (responses t)))) = ((h, c), t)
    simp [ih t]

theorem challenges_honest {m k : ℕ} (rows : Rows m k) (y : Bits (k + m)) :
    challenges (honestTranscript rows y) = rows := by
  induction m with
  | zero => cases rows; rfl
  | succ m ih =>
    change Bits (k + m) × Rows m k at rows
    obtain ⟨h, rows⟩ := rows
    change (h, challenges (honestTranscript rows (Fin.tail y))) = (h, rows)
    rw [ih]

theorem challenges_withResponses {m k : ℕ} (rows : Rows m k) (c : Bits m) :
    challenges (withResponses rows c) = rows := by
  induction m with
  | zero => cases rows; rfl
  | succ m ih =>
    change Bits (k + m) × Rows m k at rows
    obtain ⟨h, rows⟩ := rows
    change (h, challenges (withResponses rows (Fin.tail c))) = (h, rows)
    rw [ih]

theorem responses_withResponses {m k : ℕ} (rows : Rows m k) (c : Bits m) :
    responses (withResponses rows c) = c := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    change Bits (k + m) × Rows m k at rows
    obtain ⟨h, rows⟩ := rows
    change cons (c 0) (responses (withResponses rows (Fin.tail c))) = c
    rw [ih]
    exact Fin.cons_self_tail c

/-- The label returned by lookup satisfies all challenges and responses. -/
theorem honest_lookup {m k : ℕ} (t : PublicTranscript m k) (z : Bits k) :
    honestTranscript (challenges t) (lookup t z) = t := by
  induction m with
  | zero => cases t; rfl
  | succ m ih =>
    change (Bits (k + m) × Bool) × PublicTranscript m k at t
    obtain ⟨⟨h, c⟩, t⟩ := t
    let u := lookup t z
    change ((h, innerProduct (cons true h) (cons (xor c (innerProduct h u)) u)),
      honestTranscript (challenges t) (Fin.tail (cons (xor c (innerProduct h u)) u))) =
      ((h, c), t)
    simp [innerProduct, u, ih]

/-- Public lookup is a bijection from free coordinates to the honest fiber
of the complete public transcript. -/
def fiberEquiv {m k : ℕ} (t : PublicTranscript m k) :
    Bits k ≃ { y : Bits (k + m) // honestTranscript (challenges t) y = t } where
  toFun z := ⟨lookup t z, honest_lookup t z⟩
  invFun y := privateIndex (m := m) y.val
  left_inv := privateIndex_lookup t
  right_inv y := by
    apply Subtype.ext
    change lookup t (privateIndex (m := m) y.val) = y.val
    have h := lookup_honest (challenges t) y.val
    rw [y.property] at h
    exact h

/-- For fixed receiver rows the honest response bits and the private index
are a bijective re-encoding of the full label. -/
def fixedRowsEquiv {m k : ℕ} (rows : Rows m k) : Bits (k + m) ≃ Bits m × Bits k where
  toFun y := (responses (honestTranscript rows y), privateIndex (m := m) y)
  invFun p := lookup (withResponses rows p.1) p.2
  left_inv y := by
    dsimp only
    have h := withResponses_challenges_responses (honestTranscript rows y)
    rw [challenges_honest] at h
    rw [h, lookup_honest]
  right_inv p := by
    dsimp only
    have ht := honest_lookup (withResponses rows p.1) p.2
    rw [challenges_withResponses] at ht
    rw [ht, responses_withResponses, privateIndex_lookup]

/-- A uniform full label gives a uniform pair of response bits and private
index for any fixed sequence of valid receiver rows. -/
theorem fixedRows_uniform {m k : ℕ} (rows : Rows m k) :
    (PMF.uniformOfFintype (Bits (k + m))).map (fixedRowsEquiv rows) =
      PMF.uniformOfFintype (Bits m × Bits k) := by
  classical
  ext p
  rw [PMF.map_apply, tsum_eq_single ((fixedRowsEquiv rows).symm p)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr (fixedRowsEquiv rows)]
  · intro y hy
    have hn : p ≠ fixedRowsEquiv rows y := by
      intro h
      exact hy ((fixedRowsEquiv rows).eq_symm_apply.mpr h.symm)
    simp [hn]

/-- Decode a bit string of exactly the expected width. -/
def decodeBits (n : ℕ) (word : Message) : Option (Bits n) :=
  if h : word.length = n then some (fun i => word.get (Fin.cast h.symm i)) else none

@[simp] theorem decodeBits_ofFn {n : ℕ} (word : Bits n) :
    decodeBits n (List.ofFn word) = some word := by
  simp [decodeBits]

/-- Encode the full challenge, including its mandated zero prefix and pivot. -/
def encodeRow {n : ℕ} (position : ℕ) (suffix : Bits n) : Message :=
  List.replicate position false ++ true :: List.ofFn suffix

/-- Validate width, leading zeroes and pivot before accepting a challenge. -/
def decodeRow (n position : ℕ) (word : Message) : Option (Bits n) :=
  if word.take position = List.replicate position false then
    match word.drop position with
    | true :: suffix => decodeBits n suffix
    | _ => none
  else none

@[simp] theorem decodeRow_encodeRow {n : ℕ} (position : ℕ) (suffix : Bits n) :
    decodeRow n position (encodeRow position suffix) = some suffix := by
  have htake : (encodeRow position suffix).take position = List.replicate position false := by
    simp [encodeRow]
  have hdrop : (encodeRow position suffix).drop position = true :: List.ofFn suffix := by
    simp [encodeRow]
  simp [decodeRow, htake, hdrop]

/-- For an incoming full-width row, validate it before taking the inner
product with the suffix of the label starting at that row's pivot. -/
def respond {n : ℕ} (position : ℕ) (word : Message) (labelSuffix : Bits (n + 1)) : Option Bool :=
  (decodeRow n position word).map fun row => innerProduct (cons true row) labelSuffix

@[simp] theorem respond_encodeRow {n : ℕ} (position : ℕ) (row : Bits n)
    (labelSuffix : Bits (n + 1)) :
    respond position (encodeRow position row) labelSuffix =
      some (innerProduct (cons true row) labelSuffix) := by
  simp [respond]

/-- Serialize the completed exchanges into sender-response/receiver-challenge
pairs in increasing pivot order. -/
def encodeFrom : {m k : ℕ} → ℕ → PublicTranscript m k → Transcript
  | 0, _, _, _ => []
  | _ + 1, _, position, ((h, c), t) =>
    ([c], encodeRow position h) :: encodeFrom (position + 1) t

def decodeFrom : (m k : ℕ) → ℕ → Transcript → Option (PublicTranscript m k)
  | 0, _, _, [] => some ()
  | m + 1, k, position, ([c], wireRow) :: rest => do
    let h ← decodeRow (k + m) position wireRow
    let t ← decodeFrom m k (position + 1) rest
    pure ((h, c), t)
  | _, _, _, _ => none

@[simp] theorem decodeFrom_encodeFrom {m k : ℕ} (position : ℕ)
    (t : PublicTranscript m k) : decodeFrom m k position (encodeFrom position t) = some t := by
  induction m generalizing position with
  | zero => cases t; rfl
  | succ m ih =>
    change (Bits (k + m) × Bool) × PublicTranscript m k at t
    obtain ⟨⟨h, c⟩, t⟩ := t
    change decodeFrom (m + 1) k position (([c], encodeRow position h) ::
      encodeFrom (position + 1) t) = some ((h, c), t)
    rw [decodeFrom]
    simp [ih]
    rfl

def wireLookup (m k : ℕ) (t : Transcript) (index : Message) : Option Message := do
  let decoded ← decodeFrom m k 0 t
  let privateIndex ← decodeBits k index
  pure (List.ofFn (lookup decoded privateIndex))

@[simp] theorem wireLookup_encode {m k : ℕ} (t : PublicTranscript m k) (z : Bits k) :
    wireLookup m k (encodeFrom 0 t) (List.ofFn z) = some (List.ofFn (lookup t z)) := by
  simp [wireLookup]

/-- Public node check with explicit malformed-transcript rejection. -/
def verifyWireLabel (m k : ℕ) (t : Transcript) (index expected : Message) : Bool :=
  wireLookup m k t index == some expected

def honestNodeRecord {m k : ℕ} (rows : Rows m k) (y : Bits (k + m))
    (seed : Message) (hashLength : ℕ) : HonestOpening.NodeRecord where
  transcript := encodeFrom 0 (honestTranscript rows y)
  index := List.ofFn (privateIndex (m := m) y)
  seed := seed
  hashLength := hashLength

theorem honestNodeRecord_verifies {m k : ℕ} (rows : Rows m k) (y : Bits (k + m))
    (seed hash : Message) (h : List.ofFn y = seed ++ hash) :
    let record := honestNodeRecord rows y seed hash.length
    verifyWireLabel m k record.transcript record.index (record.seed ++ hash) = true := by
  simp [honestNodeRecord, verifyWireLabel, lookup_honest, h]

end OwfCommit.InteractiveHashing
