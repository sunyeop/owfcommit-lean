import OwfCommit.Arguments.Provers.OutputAddress
import OwfCommit.Arguments.Provers.RegisteredOpening

/-! A fixed binary output address for the live opening and the unused
private-register block. The leading flag selects between the two blocks. -/
namespace OwfCommit.NPAddressedOutput

open ClassicalInteraction ArgumentReduction ProverInstruments HamiltonianProtocol
open NPReachableRows NPRowRegister NPOutputAddress

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def flagWord : Bits 1 ≃ Bool where
  toFun f := f 0
  invFun b _ := b
  left_inv f := funext fun i => congrArg f (Subsingleton.elim 0 i)
  right_inv _ := rfl

private def extend {p w : ℕ} (word : Bits p) : Bits w := fun i =>
  if h : i.val < p then word ⟨i.val,h⟩ else false

private def firstBits {p w : ℕ} (fits : p ≤ w) (word : Bits w) : Bits p :=
  fun i => word (Fin.castLE fits i)

private theorem firstBits_extend {p w : ℕ} (fits : p ≤ w) (word : Bits p) :
    firstBits fits (extend word : Bits w) = word := by
  funext i
  simp [firstBits,extend,i.isLt]

private def readPayload {p w : ℕ} (fits : p ≤ w) (word : Bits w) : Option (Bits p) :=
  let payload := firstBits fits word
  if List.ofFn (extend payload : Bits w) = List.ofFn word then some payload else none

@[simp] private theorem readPayload_extend {p w : ℕ} (fits : p ≤ w) (word : Bits p) :
    readPayload fits (extend word : Bits w) = some word := by
  simp [readPayload,firstBits_extend]

private theorem extend_of_readPayload {p w : ℕ} (fits : p ≤ w) (word : Bits w) (payload : Bits p)
    (h : readPayload fits word = some payload) : (extend payload : Bits w) = word := by
  unfold readPayload at h
  dsimp only at h
  split at h
  · rename_i canonical
    obtain rfl := Option.some.inj h
    exact List.ofFn_injective canonical
  · contradiction

structure Hardware (C : Type) where
  live : Layout C
  memory : ℕ
  memoryBits : ℕ
  memoryFits : memory ≤ 2^memoryBits

namespace Hardware

variable {C : Type} (H : Hardware C)

abbrev Address := H.live.Address ⊕ Fin H.memory
abbrev payloadWidth := max H.live.width H.memoryBits
abbrev width := 1 + H.payloadWidth

private def split : Bits H.width ≃ Bool × Bits H.payloadWidth :=
  (TwoPhaseCommitment.splitTape 1 H.payloadWidth).trans (Equiv.prodCongr flagWord (Equiv.refl _))

private def encodeMemory (i : Fin H.memory) : Bits H.memoryBits :=
  (NPFastBinary.binary H.memoryBits).symm (Fin.castLE H.memoryFits i)

private def decodeMemory (word : Bits H.memoryBits) : Option (Fin H.memory) :=
  let i := NPFastBinary.binary H.memoryBits word
  if h : i.val < H.memory then some ⟨i.val,h⟩ else none

@[simp] private theorem decodeMemory_encodeMemory (i : Fin H.memory) :
    H.decodeMemory (H.encodeMemory i) = some i := by
  simp [decodeMemory,encodeMemory,i.isLt]

private theorem encodeMemory_of_decodeMemory {i : Fin H.memory} {word : Bits H.memoryBits}
    (h : H.decodeMemory word = some i) : H.encodeMemory i = word := by
  unfold decodeMemory at h
  dsimp only at h
  split at h
  · have value := congrArg Fin.val (Option.some.inj h)
    apply (NPFastBinary.binary H.memoryBits).injective
    rw [encodeMemory,Equiv.apply_symm_apply]
    exact Fin.ext value.symm
  · contradiction

/-- False marks the live block and true marks the rejection block. The
shorter payload is extended by trailing zeros to the common width. -/
def encode : H.Address → Bits H.width
  | .inl a => (H.split).symm (false,extend (H.live.encode a))
  | .inr i => (H.split).symm (true,extend (H.encodeMemory i))

def decode (word : Bits H.width) : Option H.Address :=
  let (flag,payload) := H.split word
  if flag then ((readPayload (le_max_right H.live.width H.memoryBits) payload).bind H.decodeMemory).map Sum.inr
  else ((readPayload (le_max_left H.live.width H.memoryBits) payload).bind H.live.decode).map Sum.inl

@[simp] theorem decode_encode (a : H.Address) : H.decode (H.encode a) = some a := by
  cases a <;> simp [decode,encode]

theorem encode_of_decode {word : Bits H.width} {a : H.Address} (h : H.decode word = some a) :
    H.encode a = word := by
  let part := H.split word
  change (if part.1 then ((readPayload (le_max_right H.live.width H.memoryBits) part.2).bind H.decodeMemory).map Sum.inr
    else ((readPayload (le_max_left H.live.width H.memoryBits) part.2).bind H.live.decode).map Sum.inl) = some a at h
  cases flag : part.1 with
  | false =>
    rw [flag,ite_eq_right Bool.false_ne_true] at h
    obtain ⟨out,branch,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨payload,decoded,read⟩ := Option.bind_eq_some_iff.mp branch
    subst a
    apply H.split.injective
    rw [encode,Equiv.apply_symm_apply]
    exact Prod.ext flag.symm (by
      change extend (H.live.encode out) = part.2
      rw [H.live.encode_of_decode read]
      exact extend_of_readPayload (le_max_left ..) part.2 payload decoded)
  | true =>
    rw [flag,ite_eq_left rfl] at h
    obtain ⟨out,branch,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨payload,decoded,read⟩ := Option.bind_eq_some_iff.mp branch
    subst a
    apply H.split.injective
    rw [encode,Equiv.apply_symm_apply]
    exact Prod.ext flag.symm (by
      change extend (H.encodeMemory out) = part.2
      rw [H.encodeMemory_of_decodeMemory read]
      exact extend_of_readPayload (le_max_right ..) part.2 payload decoded)

theorem decode_eq_none_iff (word : Bits H.width) : H.decode word = none ↔ ¬ ∃ a, word = H.encode a := by
  constructor
  · rintro rejected ⟨a,rfl⟩
    simp at rejected
  · intro unused
    cases h : H.decode word with
    | none => rfl
    | some a => exact (unused ⟨a,(H.encode_of_decode h).symm⟩).elim

def embedding : H.Address ↪ Bits H.width where
  toFun := H.encode
  inj' _ _ same := Option.some.inj (by simpa only [decode_encode] using congrArg H.decode same)

def finEmbedding : H.Address ↪ Fin (2^H.width) := H.embedding.trans (NPFastBinary.binary H.width).toEmbedding

/-- Apply a local readout only to a decoded live coordinate. Rejected
and unused hardware words both give no opening labels. -/
def readWith {X : Type} (read : H.live.Address → X) (word : Bits H.width) : Option X :=
  (H.decode word).bind fun
    | .inl a => some (read a)
    | .inr _ => none

@[simp] theorem readWith_live {X : Type} (read : H.live.Address → X) (a : H.live.Address) :
    H.readWith read (H.encode (.inl a)) = some (read a) := by simp [readWith]

@[simp] theorem readWith_rejected {X : Type} (read : H.live.Address → X) (i : Fin H.memory) :
    H.readWith read (H.encode (.inr i)) = none := by simp [readWith]

theorem readWith_unused {X : Type} (read : H.live.Address → X) (word : Bits H.width)
    (unused : ¬ ∃ a, word = H.encode a) : H.readWith read word = none := by
  rw [readWith,(H.decode_eq_none_iff word).mpr unused]
  rfl

/-- The external transcript is recovered from the classical row and
the decoded public slot. No local basis enumeration is needed. -/
def publicTranscript (a : H.live.Address) : Transcript :=
  let row := a.1.2.val
  ((edgeOrder row.graph.vertices)[a.1.1.val]?.map row.commitments).getD []

def readTranscript (word : Bits H.width) : Option Transcript := H.readWith H.publicTranscript word

end Hardware

section Registered

noncomputable section

open private OwfCommit.OpeningMixture.coords from OwfCommit.Opening.OpeningMixture
open private OwfCommit.NPLocalScoreSum.branchPlacement from OwfCommit.Arguments.Provers.LocalScoreSum
open private OwfCommit.NPResponseLeaf.fixed_transcript OwfCommit.NPResponseLeaf.liveRow from OwfCommit.Arguments.Provers.ResponseLeaf

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (T : Register (U.Control A n)) (ctrl : NPRowCodec.ControlCodec (U.Control A n))
  (slots slotBits rowWidth coordinateBits : ℕ)
  (slotFits : slots ≤ 2^slotBits)
  (rowFits : ∀ r : T.Key, (NPRowCodec.encode ctrl r.val).length ≤ rowWidth)
  (coordinateFits : ∀ q : Fin slots × T.Key, (NPRegisteredOpening.leaf U A P n T q).dim ≤ 2^coordinateBits)

local notation "leaf" => NPRegisteredOpening.leaf (m := slots) U A P n T
local notation "S" => NPRegisteredOpening.shared U A P n T slots

def registeredLayout : Layout (U.Control A n) :=
  ⟨ctrl,T,slots,slotBits,rowWidth,coordinateBits,(fun q => (leaf q).dim),slotFits,rowFits,coordinateFits⟩

variable (memory memoryBits : ℕ) (memoryFits : memory ≤ 2^memoryBits)

def registeredHardware : Hardware (U.Control A n) :=
  ⟨registeredLayout U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits,
    memory,memoryBits,memoryFits⟩

local notation "H" => registeredHardware U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits
  coordinateFits memory memoryBits memoryFits

private def originalCoordinates : Fin ((S).dim + memory) ≃ (H).Address :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (OwfCommit.OpeningMixture.coords leaf) (Equiv.refl _))

local notation "old" => originalCoordinates U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits
  coordinateFits memory memoryBits memoryFits

/-- Embed the old live basis and residual channel basis in the single
addressed register. Its live formula uses the explicit decoded row. -/
def outputEmbedding : Fin ((S).dim + memory) ↪ Fin (2^(H).width) :=
  (old).toEmbedding.trans (H).finEmbedding

/-- Decode a hardware basis index to the corresponding original opening
or rejection coordinate. Unallocated addresses have no original index. -/
def outputLookup (i : Fin (2^(H).width)) : Option (Fin ((S).dim + memory)) :=
  ((H).decode ((NPFastBinary.binary (H).width).symm i)).map (old).symm

@[simp] theorem outputLookup_embedding (i : Fin ((S).dim + memory)) :
    outputLookup U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
      memory memoryBits memoryFits (outputEmbedding U A P n T ctrl slots slotBits rowWidth coordinateBits
        slotFits rowFits coordinateFits memory memoryBits memoryFits i) = some i := by
  let b := NPFastBinary.binary (H).width
  let e := old
  change ((H).decode (b.symm (b ((H).encode (e i))))).map e.symm = some i
  rw [Equiv.symm_apply_apply,Hardware.decode_encode,Option.map_some,Equiv.symm_apply_apply]

theorem outputLookup_eq_some_iff {i : Fin (2^(H).width)} {j : Fin ((S).dim + memory)} :
    outputLookup U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
      memory memoryBits memoryFits i = some j ↔
      outputEmbedding U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
        memory memoryBits memoryFits j = i := by
  constructor
  · intro h
    let b := NPFastBinary.binary (H).width
    let e := old
    change ((H).decode (b.symm i)).map e.symm = some j at h
    obtain ⟨a,decoded,recovered⟩ := Option.map_eq_some_iff.mp h
    have addr : e j = a := by rw [← recovered,Equiv.apply_symm_apply]
    change b ((H).encode (e j)) = i
    rw [addr,(H).encode_of_decode decoded,Equiv.apply_symm_apply]
  · rintro rfl
    exact outputLookup_embedding U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
      memory memoryBits memoryFits j

theorem outputEmbedding_live (q : Fin slots × T.Key) (i : Fin (leaf q).dim) :
    outputEmbedding U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
      memory memoryBits memoryFits (finSumFinEquiv (.inl (NPLeafBlocks.coord leaf q i))) =
      (PermutationDecoder.binary (H).width) ((H).encode (.inl ⟨q,i⟩)) := by
  simp only [outputEmbedding,originalCoordinates,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,NPLeafBlocks.coord,
    Function.Embedding.coeFn_mk,
    OwfCommit.NPLocalScoreSum.branchPlacement,Hardware.finEmbedding,Hardware.embedding]
  let e := OwfCommit.OpeningMixture.coords leaf
  change (NPFastBinary.binary (H).width) ((H).encode (.inl (e (e.symm ⟨q,i⟩)))) = _
  rw [Equiv.apply_symm_apply,NPFastBinary.binary_eq]

theorem outputEmbedding_rejected (i : Fin memory) :
    outputEmbedding U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
      memory memoryBits memoryFits (finSumFinEquiv (.inr i)) =
      (PermutationDecoder.binary (H).width) ((H).encode (.inr i)) := by
  simp only [outputEmbedding,originalCoordinates,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr,
    Hardware.finEmbedding,Hardware.embedding,Function.Embedding.coeFn_mk,NPFastBinary.binary_eq]
  rfl

theorem readTranscript_live (a : (H).live.Address) :
    (H).readTranscript ((H).encode (.inl a)) = some ((leaf a.1).transcript a.2) := by
  rw [Hardware.readTranscript,Hardware.readWith_live]
  apply congrArg some
  let r := a.1.2.val
  exact (OwfCommit.NPResponseLeaf.fixed_transcript
    (OwfCommit.NPResponseLeaf.liveRow U A P n r.statement r.graph r.repetition r.commitments
      (T.dim_pos r a.1.2.property) r.control) a.1.1 a.2).symm

/-- Read the existing concrete leaf's labels after decoding its explicit
address. This uses the native local leaf readout within the selected block. -/
def readLabels (word : Bits (H).width) : Option (Transcript × Bool × Message) :=
  (H).readWith (fun a => ((leaf a.1).transcript a.2,(leaf a.1).bit a.2,(leaf a.1).witness a.2)) word

theorem readLabels_live (a : (H).live.Address) :
    readLabels U A P n T ctrl slots slotBits rowWidth coordinateBits slotFits rowFits coordinateFits
      memory memoryBits memoryFits ((H).encode (.inl a)) =
      some ((leaf a.1).transcript a.2,(leaf a.1).bit a.2,(leaf a.1).witness a.2) := by
  simp [readLabels]

end
end Registered
end OwfCommit.NPAddressedOutput
