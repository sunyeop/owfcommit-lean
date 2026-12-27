import OwfCommit.Hashing.TargetReduction.Compute
import OwfCommit.Hashing.TargetReduction.Update

/-! Uniform preprocessing and output extraction at a single compression call. The edit changes precisely one component matrix and preserves all padding bits. -/
namespace OwfCommit.TargetReductionEdit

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
open TargetReductionEncoding (key capacity data out full length fits_length)
open TargetReductionCore (Key expand step)
open TargetReductionFields
open TargetReductionStep (trial)
open TargetReductionCompute (unpack_data expanded)
open TargetReductionUpdate (update force_code)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a d T : X → ℕ} {u : X → Word} (L : Instance)

theorem map_update {Y Z I : Type} [DecidableEq I] (f : Y → Z) (m : I → Y) (i : I) (x : Y) :
    Function.update (fun j => f (m j)) i (f x) = fun j => f ((Function.update m i x) j) := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem inner {k : ∀ x, Key (L.v (n x)) (a x) (d x) (T x)}
    {w : ∀ x, Bits (d x)} {y : ∀ x, Bits (L.v (n x))}
    {t : ∀ x, Fin (T x)} {j : ∀ x, Fin (L.v (n x))}
    (h : Fits r u) (N : Num r u n) (A : Num r u a) (D : Num r u d) (P : Num r u T)
    (K : Computes r u (fun x => fields (k x))) (W : BitCode r u w) (Y : BitCode r u y)
    (I : Num r u (fun x => (t x).val)) (J : Num r u (fun x => (j x).val)) :
    BitCode r u (fun x => (trial (L.g (n x)) (a x) (d x) (T x)).read (t x,j x) (k x) (w x)) ∧
    Computes r u (fun x => fields ((trial (L.g (n x)) (a x) (d x) (T x)).edit
      (t x,j x) (y x) (k x) (w x))) := by
  have V := WordAlgorithmWidth.invoke L.program h N
  obtain ⟨pre,off,post,middle⟩ := parse (k := k) h V A D P K
  have E := expanded L (k := k) h N A D P K W
  have R := read_row (M := fun x => expand (k x).1.1 (w x)) (i := t) h E I V
  refine ⟨R,?_⟩
  have G := primitive L h N R
  have H := read_row (M := fun x i => NativeTargetHash.pack ((k x).2 i))
    (i := t) h middle I (times h A V)
  have F := force_code (M := fun x => (k x).2 (t x)) (i := j) h J H A G Y
  have Z := update (i := t) (M := fun x i => NativeTargetHash.pack ((k x).2 i)) h P I middle F
  apply (cat h (cat h (cat h pre off) post) Z).output
  intro x
  dsimp only
  rw [map_update (fun M => NativeTargetHash.pack M) (k x).2]
  rfl

variable {i : ∀ x, Fin (L.v (n x)+1)} {B : ∀ x, Fin (T x*L.v (n x))}
  {k : ∀ x, Bits (capacity (L.v (n x)) (T x))} {w : ∀ x, Bits (T x*L.v (n x)+1)}
  {y : ∀ x, Bits (L.v (n x))} {t : ∀ x, Fin (T x)} {j : ∀ x, Fin (L.v (n x))}

theorem run (h : Fits r u) (N : Num r u n) (P : Num r u T)
    (A : Num r u (fun x => (i x).val)) (Q : Num r u (fun x => (B x).val))
    (K : BitCode r u k) (W : BitCode r u w) (Y : BitCode r u y)
    (I : Num r u (fun x => (t x).val)) (J : Num r u (fun x => (j x).val)) :
    BitCode r u (fun x => (full (L.g (n x)) (T x) (i x) (B x)).read
      (t x,j x) (k x) (w x)) ∧
    BitCode r u (fun x => (full (L.g (n x)) (T x) (i x) (B x)).edit
      (t x,j x) (y x) (k x) (w x)) := by
  have V := WordAlgorithmWidth.invoke L.program h N
  have M := times h P V
  have D := minus h M Q
  let localKey := fun x => (key (Nat.le_of_lt_succ (i x).isLt) (fits_length (B x)) (k x)).1
  obtain ⟨E,pad⟩ := read_key h V A D P K (fun x => Nat.le_of_lt_succ (i x).isLt)
    (fun x => fits_length (B x))
  have U := unpack_data (B := B) h M Q W
  obtain ⟨R,Z⟩ := inner L (k := localKey) (t := t) (j := j) h N A D P E U.1 Y I J
  refine ⟨R,?_⟩
  apply (cat h Z pad).output
  intro x
  exact (key_inv (Nat.le_of_lt_succ (i x).isLt) (fits_length (B x)) _ _).symm

end
end OwfCommit.TargetReductionEdit
