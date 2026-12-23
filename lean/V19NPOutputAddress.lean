import V19NPFastBinary
import V19NPRowRegister

/-! Encode a registered opening coordinate into fixed-width binary
fields. The row code is self-delimiting and the rest of its field is zero. -/
namespace OwfCommit.V19NPOutputAddress

open V19NPReachableRows V19NPRowRegister

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {C : Type}

private def padWord (width : ℕ) (word : Message) : Message :=
  word ++ List.replicate (width - word.length) false

private theorem padWord_length (width : ℕ) (word : Message) (fits : word.length ≤ width) :
    (padWord width word).length = width := by
  simp only [padWord,List.length_append,List.length_replicate]
  omega

private def padCode (ctrl : V19NPRowCodec.ControlCodec C) (width : ℕ) (row : Row C)
    (fits : (V19NPRowCodec.encode ctrl row).length ≤ width) : Bits width :=
  let word := V19NPRowCodec.encode ctrl row
  fun i => (padWord width word).get (Fin.cast (padWord_length width word fits).symm i)

private theorem ofFn_padCode (ctrl : V19NPRowCodec.ControlCodec C) (width : ℕ) (row : Row C)
    (fits : (V19NPRowCodec.encode ctrl row).length ≤ width) :
    List.ofFn (padCode ctrl width row fits) = padWord width (V19NPRowCodec.encode ctrl row) := by
  let word := padWord width (V19NPRowCodec.encode ctrl row)
  have length : word.length = width := padWord_length width _ fits
  change List.ofFn (fun i => word.get (Fin.cast length.symm i)) = word
  exact (List.ofFn_congr length word.get).symm.trans (List.ofFn_get word)

private def readPadded (ctrl : V19NPRowCodec.ControlCodec C) {width : ℕ} (payload : Bits width) : Option (Row C) :=
  let word := List.ofFn payload
  match V19NPRowCodec.parse ctrl word with
  | none => none
  | some (row,rest) =>
    if word = V19NPRowCodec.encode ctrl row ++ List.replicate rest.length false then some row else none

private theorem readPadded_padCode (ctrl : V19NPRowCodec.ControlCodec C) (width : ℕ) (row : Row C)
    (fits : (V19NPRowCodec.encode ctrl row).length ≤ width) :
    readPadded ctrl (padCode ctrl width row fits) = some row := by
  simp [readPadded,ofFn_padCode,padWord,V19NPRowCodec.parse_append]

private theorem padCode_of_readPadded (ctrl : V19NPRowCodec.ControlCodec C) {width : ℕ} (payload : Bits width)
    (row : Row C) (fits : (V19NPRowCodec.encode ctrl row).length ≤ width)
    (decoded : readPadded ctrl payload = some row) : padCode ctrl width row fits = payload := by
  unfold readPadded at decoded
  dsimp only at decoded
  cases parsed : V19NPRowCodec.parse ctrl (List.ofFn payload) with
  | none => simp [parsed] at decoded
  | some out =>
    obtain ⟨candidate,rest⟩ := out
    rw [parsed] at decoded
    by_cases canonical : List.ofFn payload = V19NPRowCodec.encode ctrl candidate ++ List.replicate rest.length false
    · have same : candidate = row := Option.some.inj (by simpa only [ite_eq_left canonical] using decoded)
      subst candidate
      have length := congrArg List.length canonical
      simp only [List.length_ofFn,List.length_append,List.length_replicate] at length
      have padding : width - (V19NPRowCodec.encode ctrl row).length = rest.length := by omega
      apply List.ofFn_injective
      rw [ofFn_padCode,padWord,padding,← canonical]
    · simp [canonical] at decoded

/-- Slot indices, row codes and local opening coordinates each have a
fixed field width. The admission check is supplied by the row register. -/
structure Layout (C : Type) where
  codec : V19NPRowCodec.ControlCodec C
  register : Register C
  slots : ℕ
  slotBits : ℕ
  rowWidth : ℕ
  coordinateBits : ℕ
  leafDim : Fin slots × register.Key → ℕ
  slotFits : slots ≤ 2^slotBits
  rowFits : ∀ r : register.Key, (V19NPRowCodec.encode codec r.val).length ≤ rowWidth
  coordinateFits : ∀ q, leafDim q ≤ 2^coordinateBits

namespace Layout

variable (L : Layout C)

abbrev Address := Σ q : Fin L.slots × L.register.Key, Fin (L.leafDim q)

abbrev width : ℕ := L.slotBits + (L.rowWidth + L.coordinateBits)

private def split : Bits L.width ≃ Bits L.slotBits × Bits L.rowWidth × Bits L.coordinateBits :=
  (TwoPhaseCommitment.splitTape L.slotBits (L.rowWidth + L.coordinateBits)).trans
    (Equiv.prodCongr (Equiv.refl _) (TwoPhaseCommitment.splitTape L.rowWidth L.coordinateBits))

/-- The contiguous word contains the slot, the zero-padded row code, and
the binary local coordinate, in that order. -/
def encode (a : L.Address) : Bits L.width :=
  (L.split).symm
    ((V19NPFastBinary.binary L.slotBits).symm (Fin.castLE L.slotFits a.1.1),
      padCode L.codec L.rowWidth a.1.2.val (L.rowFits a.1.2),
      (V19NPFastBinary.binary L.coordinateBits).symm (Fin.castLE (L.coordinateFits a.1) a.2))

private def validate (slot : ℕ) (r : Row C) (coordinate : ℕ) : Option L.Address :=
  if hs : slot < L.slots then
    @dite _ (L.register.admits r) (L.register.check r) (fun hr =>
      let q : Fin L.slots × L.register.Key := (⟨slot,hs⟩,⟨r,hr⟩)
      if hq : coordinate < L.leafDim q then some ⟨q,⟨coordinate,hq⟩⟩ else none) (fun _ => none)
  else none

/-- Decode only canonical padded rows at a real slot, an admitted row,
and an in-range opening coordinate for that row and slot. -/
def decode (word : Bits L.width) : Option L.Address :=
  let (slot,payload,coordinate) := L.split word
  (readPadded L.codec payload).bind fun r =>
    L.validate (V19NPFastBinary.binary L.slotBits slot).val r
      (V19NPFastBinary.binary L.coordinateBits coordinate).val

def fields (a : L.Address) : ℕ × Row C × ℕ := (a.1.1.val,a.1.2.val,a.2.val)

def decodeFields (word : Bits L.width) : Option (ℕ × Row C × ℕ) := (L.decode word).map L.fields

private theorem validate_fields {slot : ℕ} {r : Row C} {coordinate : ℕ} {a : L.Address}
    (h : L.validate slot r coordinate = some a) : L.fields a = (slot,r,coordinate) := by
  unfold validate at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h
        rfl
      · contradiction
    · contradiction
  · contradiction

@[simp] theorem decode_encode (a : L.Address) : L.decode (L.encode a) = some a := by
  obtain ⟨⟨slot,row⟩,coordinate⟩ := a
  unfold decode encode
  simp only [Equiv.apply_symm_apply,readPadded_padCode,Option.bind_some,Fin.val_castLE]
  unfold validate
  rw [dite_eq_left slot.isLt,dite_eq_left row.property]
  exact dite_eq_left coordinate.isLt

@[simp] theorem decodeFields_encode (a : L.Address) : L.decodeFields (L.encode a) = some (L.fields a) := by
  simp [decodeFields]

/-- Every accepted word is the canonical encoding of its decoded value. -/
theorem encode_of_decode {word : Bits L.width} {a : L.Address} (accepted : L.decode word = some a) :
    L.encode a = word := by
  let part := L.split word
  change ((readPadded L.codec part.2.1).bind (fun r => L.validate
    (V19NPFastBinary.binary L.slotBits part.1).val r
    (V19NPFastBinary.binary L.coordinateBits part.2.2).val)) = some a at accepted
  cases decoded : readPadded L.codec part.2.1 with
  | none => simp [decoded] at accepted
  | some row =>
    rw [decoded,Option.bind_some] at accepted
    have field := L.validate_fields accepted
    have slotEq := congrArg Prod.fst field
    have rowEq : a.1.2.val = row := congrArg (fun z : ℕ × Row C × ℕ => z.2.1) field
    have coordinateEq := congrArg (fun z : ℕ × Row C × ℕ => z.2.2) field
    apply L.split.injective
    unfold encode
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · apply (V19NPFastBinary.binary L.slotBits).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext slotEq
    · apply Prod.ext
      · have decodedRow : readPadded L.codec part.2.1 = some a.1.2.val := by rw [rowEq,decoded]
        exact padCode_of_readPadded L.codec part.2.1 _ (L.rowFits a.1.2) decodedRow
      · apply (V19NPFastBinary.binary L.coordinateBits).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext coordinateEq

theorem decode_eq_some_iff {word : Bits L.width} {a : L.Address} :
    L.decode word = some a ↔ word = L.encode a := by
  constructor
  · intro h
    exact (L.encode_of_decode h).symm
  · rintro rfl
    exact L.decode_encode a

theorem decode_eq_none_iff (word : Bits L.width) :
    L.decode word = none ↔ ¬ ∃ a, word = L.encode a := by
  constructor
  · rintro rejected ⟨a,rfl⟩
    simp at rejected
  · intro unused
    cases h : L.decode word with
    | none => rfl
    | some a => exact (unused ⟨a,L.decode_eq_some_iff.mp h⟩).elim

def embedding : L.Address ↪ Bits L.width where
  toFun := L.encode
  inj' _ _ same := Option.some.inj (by simpa only [decode_encode] using congrArg L.decode same)

def finEmbedding : L.Address ↪ Fin (2^L.width) := L.embedding.trans (V19NPFastBinary.binary L.width).toEmbedding

end Layout
end OwfCommit.V19NPOutputAddress
