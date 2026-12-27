import OwfCommit.Hashing.TargetReduction.Fields

/-! The uniform computation of a complete keyed step on the fixed-width domain. The input suffix is copied unchanged. -/
namespace OwfCommit.TargetReductionCompute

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
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b d T : X → ℕ} {u : X → Word} (L : Instance)

theorem unpack_data {B : ∀ x, Fin (T x * b x)} {w : ∀ x, Bits (T x * b x+1)}
    (h : Fits r u) (M : Num r u (fun x => T x*b x)) (Q : Num r u (fun x => (B x).val))
    (W : BitCode r u w) :
    BitCode r u (fun x => (data (B x) (w x)).1) ∧
    BitCode r u (fun x => (data (B x) (w x)).2) := by
  apply cut (m := fun x => length (B x)) h _ (minus h M Q) (fun _ => List.length_ofFn)
  apply W.output
  intro x
  unfold data
  exact split_words _ _

theorem expanded {k : ∀ x, Key (L.v (n x)) (a x) (d x) (T x)} {w : ∀ x, Bits (d x)}
    (h : Fits r u) (N : Num r u n) (A : Num r u a) (D : Num r u d) (P : Num r u T)
    (K : Computes r u (fun x => fields (k x))) (W : BitCode r u w) :
    BitCode r u (fun x => NativeTargetHash.pack (expand (k x).1.1 (w x))) := by
  have V := WordAlgorithmWidth.invoke L.program h N
  obtain ⟨pre,off,_,_⟩ := parse (k := k) h V A D P K
  apply (matrix_code (M := fun x => (k x).1.1.1) h pre off W).output
  intro x
  simp only [expand,Equiv.apply_symm_apply]

theorem calculate {k : ∀ x, Key (L.v (n x)) (a x) (d x) (T x)} {w : ∀ x, Bits (d x)}
    (h : Fits r u) (N : Num r u n) (A : Num r u a) (D : Num r u d) (P : Num r u T)
    (K : Computes r u (fun x => fields (k x))) (W : BitCode r u w) :
    BitCode r u (fun x => step (L.g (n x)) (k x) (w x)) := by
  have V := WordAlgorithmWidth.invoke L.program h N
  obtain ⟨_,_,post,middle⟩ := parse (k := k) h V A D P K
  have E := expanded L (k := k) h N A D P K W
  have G := digest_code L (M := fun x => (k x).2) (w := fun x => expand (k x).1.1 (w x))
    h N A P middle E
  exact linear_code (M := fun x => (k x).1.2) h (minus h D (number h 1)) post G

variable {i : ∀ x, Fin (L.v (n x)+1)} {B : ∀ x, Fin (T x*L.v (n x))}
  {k : ∀ x, Bits (capacity (L.v (n x)) (T x))} {w : ∀ x, Bits (T x*L.v (n x)+1)}

theorem run (h : Fits r u) (N : Num r u n) (P : Num r u T)
    (A : Num r u (fun x => (i x).val)) (Q : Num r u (fun x => (B x).val))
    (K : BitCode r u k) (W : BitCode r u w) :
    BitCode r u (fun x => (full (L.g (n x)) (T x) (i x) (B x)).eval (k x) (w x)) := by
  have V := WordAlgorithmWidth.invoke L.program h N
  have M := times h P V
  have D := minus h M Q
  let localKey := fun x => (key (Nat.le_of_lt_succ (i x).isLt) (fits_length (B x)) (k x)).1
  have E := (read_key h V A D P K (fun x => Nat.le_of_lt_succ (i x).isLt)
    (fun x => fits_length (B x))).1
  have U := unpack_data (B := B) h M Q W
  have Z := calculate L (k := localKey) h N A D P E U.1
  apply (cat h Z U.2).output
  intro x
  exact (join_words (a := length (B x)-1) (b := (B x).val+1)
    (c := T x * L.v (n x)) (by
      have := TargetReductionEncoding.length_add (B x)
      have := TargetReductionEncoding.positive (B x)
      omega) _ _).symm

end
end OwfCommit.TargetReductionCompute
