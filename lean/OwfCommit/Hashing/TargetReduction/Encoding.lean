import OwfCommit.Hashing.TargetReduction.Step
import OwfCommit.Hashing.TargetReduction.Adapt
import OwfCommit.Commitment.TwoPhaseCommitment

/-! Give every compression step a common domain and public key length. Unused data bits are copied, and unused key bits are preserved by the reduction. -/
namespace OwfCommit.TargetReductionEncoding

open TargetReductionMean TargetReductionLinear TargetReductionConcentration TargetReductionThreshold TargetReductionProduct TargetReductionCore TargetReductionBound TargetReductionStep TargetReductionAdapt
open TwoPhaseCommitment (splitTape)
open NativeTargetHash (pack)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r d T n B : ℕ}

def split {a b c : ℕ} (h : a+b=c) : Bits c ≃ Bits a × Bits b :=
  (Equiv.cast (congrArg Bits h.symm)).trans (splitTape a b)

def pair {a b : ℕ} {A B : Type} (e : Bits a ≃ A) (f : Bits b ≃ B) :
    Bits (a+b) ≃ A × B :=
  (splitTape a b).trans (Equiv.prodCongr e f)

def rows {a : ℕ} {A : Type} (m : ℕ) (e : Bits a ≃ A) : Bits (m*a) ≃ (Fin m → A) :=
  pack.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin m)) e)

def keySize (v r d T : ℕ) : ℕ :=
  ((T*v*d + T*v) + (d-1)*(T*r)) + T*(r*v)

def decode (v r d T : ℕ) : Bits (keySize v r d T) ≃ Key v r d T :=
  pair (pair (pair pack.symm (Equiv.refl _)) pack.symm) (rows T pack.symm)

def capacity (v T : ℕ) : ℕ := keySize v v (T*v) T

theorem fits (rv : r ≤ v) (dv : d ≤ T*v) : keySize v r d T ≤ capacity v T := by
  unfold capacity keySize
  gcongr

def key (rv : r ≤ v) (dv : d ≤ T*v) :
    Bits (capacity v T) ≃ Key v r d T × Bits (capacity v T - keySize v r d T) :=
  (split (Nat.add_sub_of_le (fits rv dv))).trans (Equiv.prodCongr (decode v r d T) (Equiv.refl _))

def length (B : Fin (T*v)) := T*v-B.val

theorem positive (B : Fin (T*v)) : 0 < length B := Nat.sub_pos_of_lt B.isLt

theorem fits_length (B : Fin (T*v)) : length B ≤ T*v := Nat.sub_le _ _

theorem length_add (B : Fin (T*v)) : length B + B.val = T*v := Nat.sub_add_cancel B.isLt.le

def data (B : Fin (T*v)) : Bits (T*v+1) ≃ Bits (length B) × Bits (B.val+1) :=
  split (by have := length_add B; omega)

def out (B : Fin (T*v)) : Bits (length B-1) × Bits (B.val+1) ≃ Bits (T*v) :=
  (split (by have := length_add B; have := positive B; omega)).symm

variable (g : Bits v → Bits v)

def full (T : ℕ) (i : Fin (v+1)) (B : Fin (T*v)) :
    Trial v (Bits (capacity v T)) (Bits (T*v+1)) (Bits (T*v)) (Fin T × Fin v) :=
  widen (trial g i.val (length B) T) (key (Nat.le_of_lt_succ i.isLt) (fits_length B)) (data B) (out B)

theorem full_bound (i : Fin (v+1)) (B : Fin (copies v n*v))
    (sep : Separated g n i.val B.val) :
    (full g (copies v n) i B).Bound g (6 * rate n) :=
  TargetReductionAdapt.secure _ _ _ _
    (TargetReductionStep.secure g sep (positive B) (length_add B))

end
end OwfCommit.TargetReductionEncoding
