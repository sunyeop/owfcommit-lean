import OwfCommit.Hashing.TargetReduction.Matrix

/-! Serialize the two outer matrices, the offset, all component matrices and the untouched padding. Every field is accessible by a bounded scan. -/
namespace OwfCommit.TargetReductionFields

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
open TargetReductionEncoding (decode key capacity keySize)
open TargetReductionCore (Key)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {a b c d T v : ℕ}

theorem split_words (h : a+b=c) (x : Bits c) :
    List.ofFn x = List.ofFn (TargetReductionEncoding.split h x).1 ++
      List.ofFn (TargetReductionEncoding.split h x).2 := by
  subst c
  exact IndexedHashCircuitValid.parts _

theorem join_words (h : a+b=c) (x : Bits a) (y : Bits b) :
    List.ofFn ((TargetReductionEncoding.split h).symm (x,y)) = List.ofFn x ++ List.ofFn y := by
  rw [split_words h,Equiv.apply_symm_apply]

def fields (k : Key v a d T) : Word :=
  ((List.ofFn (NativeTargetHash.pack k.1.1.1) ++ List.ofFn k.1.1.2) ++
    List.ofFn (NativeTargetHash.pack k.1.2)) ++ List.ofFn (keyBits k.2)

theorem fields_length (k : Key v a d T) : (fields k).length = keySize v a d T := by
  simp [fields,keySize,Nat.add_assoc]

theorem decode_inv (k : Key v a d T) : List.ofFn ((decode v a d T).symm k) = fields k := by
  have join {m n : ℕ} (x : Bits m) (y : Bits n) :
      List.ofFn ((splitTape m n).symm (x,y)) = List.ofFn x ++ List.ofFn y := join_words rfl _ _
  change List.ofFn ((splitTape _ _).symm (((splitTape _ _).symm
    (((splitTape _ _).symm (NativeTargetHash.pack k.1.1.1,k.1.1.2)),
      NativeTargetHash.pack k.1.2)),keyBits k.2)) = _
  rw [join,join,join]
  rfl

theorem key_inv (rv : a ≤ v) (dv : d ≤ T*v) (k : Key v a d T)
    (pad : Bits (capacity v T - keySize v a d T)) :
    List.ofFn ((key rv dv).symm (k,pad)) = fields k ++ List.ofFn pad := by
  change List.ofFn ((TargetReductionEncoding.split
    (Nat.add_sub_of_le (TargetReductionEncoding.fits rv dv))).symm
      ((decode v a d T).symm k,pad)) = _
  rw [join_words,decode_inv]

theorem key_eq (rv : a ≤ v) (dv : d ≤ T*v) (u : Bits (capacity v T)) :
    List.ofFn u = fields (key rv dv u).1 ++ List.ofFn (key rv dv u).2 := by
  rw [← key_inv rv dv,Prod.mk.eta,Equiv.symm_apply_apply]

section Programs

variable {X : Type} {r m v b d T : X → ℕ} {u p q : X → Word}

theorem cut (h : Fits r u) (U : Computes r u (fun x => p x ++ q x))
    (M : Num r u m) (len : ∀ x, (p x).length = m x) :
    Computes r u p ∧ Computes r u q :=
  ⟨(take h U M).output (fun x => List.take_left' (len x)),
    (WordAlgorithmSlice.drop h U M).output (fun x => List.drop_left' (len x))⟩

theorem sizes (h : Fits r u) (V : Num r u v) (B : Num r u b) (D : Num r u d) (A : Num r u T) :
    Num r u (fun x => keySize (v x) (b x) (d x) (T x)) := by
  have M := times h A V
  exact plus h (plus h (plus h (times h M D) M)
    (times h (minus h D (number h 1)) (times h A B))) (times h A (times h B V))

theorem read_key (h : Fits r u) (V : Num r u v) (B : Num r u b) (D : Num r u d) (A : Num r u T)
    {w : ∀ x, Bits (capacity (v x) (T x))} (W : BitCode r u w)
    (rv : ∀ x, b x ≤ v x) (dv : ∀ x, d x ≤ T x * v x) :
    Computes r u (fun x => fields (key (rv x) (dv x) (w x)).1) ∧
    BitCode r u (fun x => (key (rv x) (dv x) (w x)).2) :=
  cut h (W.output (fun x => key_eq (rv x) (dv x) (w x))) (sizes h V B D A)
    (fun _ => fields_length _)

theorem parse (h : Fits r u) (V : Num r u v) (B : Num r u b) (D : Num r u d) (A : Num r u T)
    {k : ∀ x, Key (v x) (b x) (d x) (T x)} (K : Computes r u (fun x => fields (k x))) :
    BitCode r u (fun x => NativeTargetHash.pack (k x).1.1.1) ∧
    BitCode r u (fun x => (k x).1.1.2) ∧
    BitCode r u (fun x => NativeTargetHash.pack (k x).1.2) ∧
    BitCode r u (fun x => keyBits (k x).2) := by
  have M := times h A V
  have F := plus h (times h M D) M
  have P := plus h F (times h (minus h D (number h 1)) (times h A B))
  unfold fields at K
  obtain ⟨head,last⟩ := cut h K P (fun x => by simp [Nat.add_assoc])
  obtain ⟨base,post⟩ := cut h head F (fun x => by simp)
  obtain ⟨pre,offset⟩ := cut h base (times h M D) (fun _ => List.length_ofFn)
  exact ⟨pre,offset,post,last⟩

end Programs

end
end OwfCommit.TargetReductionFields
