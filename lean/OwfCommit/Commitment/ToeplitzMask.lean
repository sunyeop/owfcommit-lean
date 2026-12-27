import OwfCommit.Hashing.NativeToeplitz
import OwfCommit.Trees.NativeTreeProtocol
import OwfCommit.Commitment.TwoPhaseReplay

/-!
# The serialized one-bit affine Toeplitz mask

The mask uses the one-output instance of the same affine Toeplitz matrix
read by the tree nodes. Its seed occupies a separate block of sender coins.
-/

namespace OwfCommit.ToeplitzMask

open HonestOpening TwoPhaseCommitment
open scoped BigOperators
noncomputable section

/-- The typed form of the actual mask on a well-sized packet. -/
def mask {u s : ℕ} (seed : Bits s) (word : Bits u) : Bool :=
  (NativeIHSource.matrixHash seed word : Bits 1) 0

private def bitHashAt (s u : ℕ) (seed word : Message) : Bool :=
  match InteractiveHashing.decodeBits s seed, InteractiveHashing.decodeBits u word with
  | some g, some x => mask g x
  | _, _ => false

/-- On the wire, run one affine Toeplitz row and emit its bit. -/
def bitHash (seed word : Message) : Bool :=
  bitHashAt seed.length word.length seed word

@[simp] theorem bitHash_encode {u s : ℕ} (seed : Bits s) (word : Bits u) :
    bitHash (List.ofFn seed) (List.ofFn word) = mask seed word := by
  unfold bitHash
  rw [List.length_ofFn, List.length_ofFn]
  simp only [bitHashAt, InteractiveHashing.decodeBits_ofFn]

private def singleBit : Bits 1 ≃ Bool where
  toFun b := b 0
  invFun b := fun _ => b
  left_inv b := by funext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Distinct inputs collide on exactly half of the original uniform seeds,
including any allowed surplus seed coordinates. -/
theorem collisionCount {u s : ℕ} (hfit : u+1 ≤ s) {x y : Bits u} (hxy : x ≠ y) :
    (∑ seed : Bits s, if mask seed x = mask seed y then (1 : ℝ) else 0) =
      (Fintype.card (Bits s) : ℝ) / 2 := by
  have h := NativeToeplitz.uniformCollisions
    (u := u) (a := 1) (s := s) (fun _ => by omega) x y hxy
  have same (seed : Bits s) :
      (NativeIHSource.matrixHash seed x : Bits 1) = NativeIHSource.matrixHash seed y ↔
        mask seed x = mask seed y := singleBit.injective.eq_iff.symm
  simpa only [same, Fintype.card_congr singleBit, Fintype.card_bool, Nat.cast_ofNat] using h

theorem twoUniversal {u s : ℕ} (hfit : u+1 ≤ s) :
    MaskHiding.TwoUniversal (mask (u := u) (s := s)) := by
  intro x y hxy
  rw [collisionCount hfit hxy]
  linarith

/-- The XOR of the two mask bits is exactly a fair bit under the same
honest uniform seed distribution. -/
theorem differenceLaw {u s : ℕ} (hfit : u+1 ≤ s) {x y : Bits u} (hxy : x ≠ y) :
    (PMF.uniformOfFintype (Bits s)).map (fun seed => (mask seed x).xor (mask seed y)) =
      PMF.uniformOfFintype Bool := by
  have h := NativeToeplitz.differenceLaw (u := u) (a := 1) (s := s) (fun _ => by omega) hxy
  have hm := congrArg (fun law : PMF (Bits 1) => law.map singleBit) h
  rw [PMF.map_comp, PermutationDecoder.map_uniform] at hm
  exact hm

/-- Operations on the commitment tree and the final masked message. -/
def primitives (image : Message → Message) (target : Message → Message → Message) : Primitives :=
  NativeTreeProtocol.primitives image target bitHash

/-- Exactly one seed bit per input column and one translation bit. -/
def setup (image : Message → Message) (target : Message → Message → Message)
    {input : ℕ} (keyWidth outputWidth : ℕ)
    (hashWidth : ∀ (key : Bits keyWidth) (σ : Bits (input+1)),
      (target (List.ofFn key) (List.ofFn σ)).length = outputWidth) :
    CopySetup (primitives image target) input where
  keyWidth := keyWidth
  seedWidth := input+2
  outputWidth := outputWidth
  hashWidth := hashWidth

section Packet

variable {H : Primitives} {input : ℕ} (S : CopySetup H input)

theorem packetHash_eq (hwire : H.bitHash = bitHash)
    (seed : Bits S.seedWidth) (σ : Bits (input+1)) :
    TwoPhaseReplay.packetBitHash S seed σ = mask seed σ := by
  rw [TwoPhaseReplay.packetBitHash, hwire, bitHash_encode]

theorem packetUniversal (hwire : H.bitHash = bitHash) (hfit : input+2 ≤ S.seedWidth) :
    MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash S) := by
  rw [show TwoPhaseReplay.packetBitHash S = mask from funext fun seed => funext fun σ =>
    packetHash_eq S hwire seed σ]
  exact twoUniversal hfit

/-- Exact fair difference for the hash actually read by replay. -/
theorem packetDifferenceLaw (hwire : H.bitHash = bitHash) (hfit : input+2 ≤ S.seedWidth)
    {x y : Bits (input+1)} (hxy : x ≠ y) :
    (PMF.uniformOfFintype (Bits S.seedWidth)).map (fun seed =>
      (TwoPhaseReplay.packetBitHash S seed x).xor (TwoPhaseReplay.packetBitHash S seed y)) =
      PMF.uniformOfFintype Bool := by
  simp only [packetHash_eq S hwire]
  exact differenceLaw hfit hxy

/-- The actual uniform sender tape splits into the message mask, independent
affine seed, and independent tree tape in their serialized order. -/
theorem senderTape_law (sender : ℕ) :
    (PMF.uniformOfFintype (Bits (S.senderCoins sender))).map S.senderTapeEquiv =
      PMF.uniformOfFintype (Bits (input+1) × Bits S.seedWidth × Bits sender) :=
  PermutationDecoder.map_uniform S.senderTapeEquiv

/-- On the parsed masked-bit branch, the actual sender transmits the full
sampled Toeplitz seed followed by the corresponding masked bit. -/
theorem send_masked {r₁ r₂ sender receiver : ℕ}
    (T : TreeCode H input r₁ r₂ sender receiver)
    (b : Bool) (s : Bits (S.senderCoins sender)) (t : Transcript)
    (ht : t.length = r₁+2)
    {head : CopySetup.Header input S.keyWidth}
    (hhead : S.parseHeader (r₁ := r₁) t = some head) (hchoice : head.second = false)
    (hwire : H.bitHash = bitHash) :
    (S.copyCode T).send b s t =
      List.ofFn (S.seed s) ++ [b.xor (mask (S.seed s) (S.sigma s))] := by
  have afterFirst : ¬ t.length < r₁ := by omega
  have branchTime : t.length - r₁ = 2 := by omega
  simp only [CopySetup.copyCode, CopySetup.sendWire, ite_eq_right afterFirst, branchTime,
    hhead, Option.map_some, Option.getD_some, hchoice, Bool.false_eq_true, ite_false,
    hwire, bitHash_encode]

end Packet

theorem setup_maskUniversal (image : Message → Message) (target : Message → Message → Message)
    {input keyWidth outputWidth : ℕ}
    (hashWidth : ∀ (key : Bits keyWidth) (σ : Bits (input+1)),
      (target (List.ofFn key) (List.ofFn σ)).length = outputWidth) :
    MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash (setup image target keyWidth outputWidth hashWidth)) :=
  packetUniversal _ rfl le_rfl

/-- The mask field required by the native security construction follows
from the scheduled wire primitive and its actual seed block size. -/
theorem schedule_maskUniversal (T : Schedule)
    (wire : ∀ n, 1 ≤ n → (T.primitives n).bitHash = bitHash)
    (width : ∀ n, 1 ≤ n → T.inputPred n + 2 ≤ (T.setup n).seedWidth) :
    ∀ n, 1 ≤ n → MaskHiding.TwoUniversal (TwoPhaseReplay.packetBitHash (T.setup n)) :=
  fun n hn => packetUniversal (T.setup n) (wire n hn) (width n hn)

end

end OwfCommit.ToeplitzMask
