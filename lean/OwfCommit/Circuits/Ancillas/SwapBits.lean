import OwfCommit.Circuits.Ancillas.SwapDefs

/-!
# Coordinates before and after the register exchange

The b log qubits can be wider than the w temporary qubits. In the
exchanged order the idle suffix consists of the last b-w log bits,
then the first w. This permutation is independent of the data and
temporary values, even if either register is in superposition.
-/
namespace OwfCommit.FreshAncilla

open FiniteGateSet (basis)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open CircuitExchange (act first second outside)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

def rollIndex (w b : ℕ) (le : w ≤ b) (k : Fin b) : Fin b :=
  if h : w+k.val < b then ⟨w+k.val,h⟩ else ⟨w+k.val-b,by omega⟩

variable (q w b : ℕ) (le : w ≤ b)

theorem rollIndex_onto : Function.Surjective (rollIndex w b le) := by
  intro j
  by_cases e : j.val < w
  · refine ⟨⟨b-w+j.val,by omega⟩,?_⟩
    rw [rollIndex,dite_eq_right (by dsimp only; omega)]
    apply Fin.ext
    dsimp only
    omega
  · refine ⟨⟨j.val-w,by omega⟩,?_⟩
    rw [rollIndex,dite_eq_left (by dsimp only; omega)]
    apply Fin.ext
    dsimp only
    omega

def roll (c : Fin (2^b)) : Fin (2^b) :=
  basis b (fun k => (basis b).symm c (rollIndex w b le k))

theorem roll_injective : Function.Injective (roll w b le) := by
  intro c a eq
  have same := (basis b).injective eq
  apply (basis b).symm.injective
  funext j
  obtain ⟨k,rfl⟩ := rollIndex_onto w b le j
  exact congrFun same k

def front (x : Bits q) (y : Bits b) (z : Bits w) : Bits (q+b+w) :=
  Fin.append (Fin.append x y) z

private theorem head_fixed (x : Bits q) (y : Bits b) (z : Bits w) (k : Fin q) :
    act (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl (front q w b x y z)
      (Fin.cast (swapWidth q w b) (Fin.castAdd b (Fin.castAdd w k))) = x k := by
  rw [outside _ _ _ _ _ _ _ _ (by simp) (by simp; omega)]
  change Fin.append (Fin.append x y) z (Fin.castAdd w (Fin.castAdd b k)) = _
  rw [Fin.append_left,Fin.append_left]

private theorem work_front (x : Bits q) (y : Bits b) (z : Bits w) (k : Fin w) :
    act (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl (front q w b x y z)
      (Fin.cast (swapWidth q w b) (Fin.castAdd b (Fin.natAdd q k))) = z k := by
  exact (first (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl
    (front q w b x y z) k).trans (Fin.append_right (Fin.append x y) z k)

private theorem log_back (x : Bits q) (y : Bits b) (z : Bits w) (k : Fin b) :
    act (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl (front q w b x y z)
      (Fin.cast (swapWidth q w b) (Fin.natAdd (q+w) k)) = y (rollIndex w b le k) := by
  by_cases limited : w+k.val < b
  · let j : Fin b := ⟨w+k.val,limited⟩
    have same : Fin.cast (swapWidth q w b) (Fin.natAdd (q+w) k) =
        Fin.castAdd w (Fin.natAdd q j) := by
      apply Fin.ext
      simp [j,Nat.add_assoc]
    rw [rollIndex,dite_eq_left limited,same,outside _ _ _ _ _ _ _ _
      (by simp [j]) (by exact Or.inl (Nat.add_lt_add_left limited q)),
      front,Fin.append_left,Fin.append_right]
  · let j : Fin w := ⟨w+k.val-b,by omega⟩
    have same : Fin.cast (swapWidth q w b) (Fin.natAdd (q+w) k) =
        Fin.natAdd (q+b) j := by
      apply Fin.ext
      simp [j]
      omega
    rw [rollIndex,dite_eq_right limited,same]
    apply (second (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl
      (front q w b x y z) j).trans
    let u : Fin b := ⟨j.val,by omega⟩
    change Fin.append (Fin.append x y) z (Fin.castAdd w (Fin.natAdd q u)) = y u
    rw [Fin.append_left,Fin.append_right]

theorem exchanged_bits (x : Bits q) (y : Bits b) (z : Bits w) (k : Fin (q+w+b)) :
    act (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl (front q w b x y z)
      (Fin.cast (swapWidth q w b) k) =
        Fin.append (Fin.append x z) (fun j => y (rollIndex w b le j)) k := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact head_fixed q w b le x y z i
    · rw [Fin.append_right]
      exact work_front q w b le x y z i
  · rw [Fin.append_right]
    exact log_back q w b le x y z j

def swapCoord (i : Fin (2^q)) (c : Fin (2^b)) (u : Fin (2^w)) :=
  pairBasis (q+b) w (pairBasis q b (i,c),u)

def packed (i : Fin (2^q)) (c : Fin (2^b)) (u : Fin (2^w)) :=
  front q w b ((basis q).symm i) ((basis b).symm c) ((basis w).symm u)

theorem packed_basis (i : Fin (2^q)) (c : Fin (2^b)) (u : Fin (2^w)) :
    basis (q+b+w) (packed q w b i c u) = swapCoord q w b i c u := by
  simp only [swapCoord,pairBasis_apply,Equiv.symm_apply_apply,packed,front]

private theorem cast_basis {m n : ℕ} (e : m = n) (x : Bits n) :
    Fin.cast (congrArg (2^·) e).symm (basis n x) = basis m (fun k => x (Fin.cast e k)) := by
  subst n
  rfl

theorem swap_address (i : Fin (2^q)) (c : Fin (2^b)) (u : Fin (2^w)) :
    Fin.cast (congrArg (2^·) (swapWidth q w b)).symm
      (basis (q+b+w) (act (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl
        (packed q w b i c u))) =
    pairBasis (q+w) b (pairBasis q w (i,u),roll w b le c) := by
  rw [cast_basis]
  simp only [pairBasis_apply,Equiv.symm_apply_apply,roll,packed]
  apply congrArg (basis _)
  funext k
  exact exchanged_bits q w b le _ _ _ k

end OwfCommit.FreshAncilla
