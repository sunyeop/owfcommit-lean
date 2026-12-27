import OwfCommit.Machines.WordAlgorithms.Sum

/-!
# Recovering the original size after adding a transcript bank

The public parameter and the expanded size suffice to regenerate the
old size. For fixed parameter, the expanded size increases strictly
with the old size. A bounded sum counts exactly its predecessors.
-/
namespace OwfCommit.TranscriptCircuit

open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times power fuel)
open WordAlgorithmSum (testLt numEq)
open GateArithmeticTable (room lift index)
open WordAlgorithmGrowth (Poly const)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def capacity (c k s : ℕ) := c*(s+1)^k

def bankWidth (c k n s : ℕ) := (n+1)^2*(capacity c k s+2)

def largeSize (c k n s : ℕ) := s + bankWidth c k n s

theorem bankWidth_mono (c k n : ℕ) : Monotone (bankWidth c k n) := by
  intro a b h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ h) k)) 2)

theorem largeSize_strict (c k n : ℕ) : StrictMono (largeSize c k n) := by
  intro a b h
  exact Nat.add_lt_add_of_lt_of_le h (bankWidth_mono c k n h.le)

theorem n_le_largeSize (c k n s : ℕ) : n ≤ largeSize c k n s := by
  have h : n+1 ≤ (n+1)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 2 by decide)
  have h' : (n+1)^2 ≤ bankWidth c k n s :=
    Nat.le_mul_of_pos_right _ (by omega : 0 < capacity c k s + 2)
  unfold largeSize
  omega

/-- This total function can be evaluated without a certificate that
the given size came from a valid enlargement. -/
def smallSize (c k n z : ℕ) : ℕ :=
  ∑ i : Fin z, if largeSize c k n i.val < z then 1 else 0

theorem smallSize_largeSize (c k n s : ℕ) :
    smallSize c k n (largeSize c k n s) = s := by
  have strict := largeSize_strict c k n
  have bound : s ≤ largeSize c k n s := strict.id_le s
  simp only [smallSize,strict.lt_iff_lt]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < s then (1 : ℕ) else 0),
    ← Finset.sum_filter]
  have e : (Finset.range (largeSize c k n s)).filter (fun i => i < s) = Finset.range s := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨lt_of_lt_of_le h bound,h⟩⟩
  simp [e]

theorem largeSize_exists_iff (c k n z : ℕ) :
    (∃ s, largeSize c k n s = z) ↔ largeSize c k n (smallSize c k n z) = z := by
  constructor
  · rintro ⟨s,rfl⟩
    rw [smallSize_largeSize]
  · exact fun h => ⟨_,h⟩

variable (c k : ℕ) {X : Type} {r n s z : X → ℕ} {u : X → Message}

theorem capacity_computes (F : Fits r u) (S : Computes r u (digits s)) :
    Computes r u (digits fun x => capacity c k (s x)) :=
  fuel F S c k

theorem bankWidth_computes (F : Fits r u) (N : Computes r u (digits n))
    (S : Computes r u (digits s)) :
    Computes r u (digits fun x => bankWidth c k (n x) (s x)) :=
  times F (power F (plus F N (number F 1)) 2)
    (plus F (capacity_computes c k F S) (number F 2))

theorem largeSize_computes (F : Fits r u) (N : Computes r u (digits n))
    (S : Computes r u (digits s)) :
    Computes r u (digits fun x => largeSize c k (n x) (s x)) :=
  plus F S (bankWidth_computes c k F N S)

theorem smallSize_computes (F : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (digits z)) :
    Computes r u (digits fun x => smallSize c k (n x) (z x)) := by
  apply WordAlgorithmSum.sum F Z
    (f := fun x i => if largeSize c k (n x) i.val < z x then 1 else 0)
  have R := room F Z
  have C := largeSize_computes c k R (lift F Z N) (index F Z)
  exact testLt R C (lift F Z Z) (number R 1) (number R 0)

theorem recover_size (F : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (digits fun x => largeSize c k (n x) (s x))) :
    Computes r u (digits s) :=
  numEq (smallSize_computes c k F N Z) (fun x => smallSize_largeSize c k (n x) (s x))

theorem capacity_poly (S : Poly r s) : Poly r (fun x => capacity c k (s x)) :=
  (const r c).mul ((S.add (const r 1)).pow k)

theorem bankWidth_poly (N : Poly r n) (S : Poly r s) :
    Poly r (fun x => bankWidth c k (n x) (s x)) :=
  ((N.add (const r 1)).pow 2).mul ((capacity_poly c k S).add (const r 2))

theorem largeSize_poly (N : Poly r n) (S : Poly r s) :
    Poly r (fun x => largeSize c k (n x) (s x)) :=
  S.add (bankWidth_poly c k N S)

end OwfCommit.TranscriptCircuit
