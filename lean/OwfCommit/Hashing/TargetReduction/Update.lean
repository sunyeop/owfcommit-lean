import OwfCommit.Hashing.TargetReduction.Fields

/-! Bounded bit and row replacements, including exact evaluation of the conditioned random matrix. -/
namespace OwfCommit.TargetReductionUpdate

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open LengthPreservingHashEndpoint (Instance)
open HonestImplementationBits (dot width)
open TargetReductionLinear (MatrixKey linear affine)
open TargetReductionProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open TargetReductionMatrix
open TargetReductionLinear (flip move force diff)
open WordAlgorithmVector (eqWord)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a b : X → ℕ} {u : X → Word}

theorem update {i : ∀ x, Fin (a x)} {M : ∀ x, Fin (a x) → Bits (b x)}
    {y : ∀ x, Bits (b x)} (h : Fits r u) (A : Num r u a)
    (I : Num r u (fun x => (i x).val)) (M0 : BitCode r u (fun x => NativeTargetHash.pack (M x)))
    (Y : BitCode r u y) :
    BitCode r u (fun x => NativeTargetHash.pack (Function.update (M x) (i x) (y x))) := by
  apply IndexedHashCircuitRows.flatten (v := fun x => Function.update (M x) (i x) (y x)) h A
  let p := fun j : Range a => j.1
  have f := room h A
  have old := WordAlgorithmPair.tail f
  have B := lift h A (width h Y)
  have J := GateArithmeticTable.index h A
  have S := read_row (M := fun j => M (p j)) (i := fun j => j.2)
    f (old.seq (M0.restrict p)) J B
  apply (eqWord f J (lift h A I) (old.seq (Y.restrict p)) S).output
  intro j
  by_cases e : j.2 = i (p j)
  · simp [show j.2 = i j.1 from e,p]
  · have ne : j.2.val ≠ (i j.1).val := fun a => e (Fin.ext a)
    simp [ne,show j.2 ≠ i j.1 from e,p]

theorem flip_bit {i : ∀ x, Fin (a x)} {w : ∀ x, Bits (a x)} {y : X → Bool}
    (h : Fits r u) (I : Num r u (fun x => (i x).val))
    (W : BitCode r u w) (Y : Computes r u (fun x => [y x])) :
    BitCode r u (fun x => flip (i x) (y x) (w x)) := by
  have A := width h W
  apply WordAlgorithmTable.bits (g := fun x => flip (i x) (y x) (w x)) h A
  let p := fun j : Range a => j.1
  have f := room h A
  have old := WordAlgorithmPair.tail f
  have J := GateArithmeticTable.index h A
  have cur := readBit (v := fun j => w (p j)) (i := fun j => j.2) f (old.seq (W.restrict p)) J
  have adjust := WordAlgorithmBit.xor f cur (old.seq (Y.restrict p))
  apply (eqWord f J (lift h A I) adjust cur).output
  intro j
  simp only [TargetReductionLinear.flip,Fin.ext_iff,p]
  split <;> rfl

theorem move_code {M : ∀ x, MatrixKey (a x) (b x)} {i : ∀ x, Fin (a x)}
    {t : ∀ x, Bits (b x)} (h : Fits r u) (I : Num r u (fun x => (i x).val))
    (M0 : BitCode r u (fun x => NativeTargetHash.pack (M x))) (T : BitCode r u t)
    (A : Num r u a) :
    BitCode r u (fun x => NativeTargetHash.pack (move (i x) (t x) (M x))) := by
  have B := width h T
  apply IndexedHashCircuitRows.flatten (v := fun x => move (i x) (t x) (M x)) h B
  let p := fun j : Range b => j.1
  have f := room h B
  have old := WordAlgorithmPair.tail f
  have J := GateArithmeticTable.index h B
  have S := read_row (M := fun j => M (p j)) (i := fun j => j.2) f
    (old.seq (M0.restrict p)) J (lift h B A)
  have Y := readBit (v := fun j => t (p j)) (i := fun j => j.2)
    f (old.seq (T.restrict p)) J
  exact flip_bit (i := fun j => i (p j)) f (lift h B I) S Y

theorem force_code {M : ∀ x, MatrixKey (a x) (b x)} {i : ∀ x, Fin (a x)}
    {x y : ∀ z, Bits (a z)} (h : Fits r u) (I : Num r u (fun z => (i z).val))
    (M0 : BitCode r u (fun z => NativeTargetHash.pack (M z))) (B : Num r u b)
    (X0 : BitCode r u x) (Y : BitCode r u y) :
    BitCode r u (fun z => NativeTargetHash.pack (force (i z) (x z) (y z) (M z))) := by
  have U := linear_code (M := M) h B M0 X0
  have V := linear_code (M := M) h B M0 Y
  exact move_code (i := i) (M := M) h I M0 (xorWords h U V) (width h X0)

end
end OwfCommit.TargetReductionUpdate
