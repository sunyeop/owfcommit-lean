import OwfCommit.Arguments.Provers.FastBinary

/-! A product basis with a power-of-two workspace stores its workspace
in the low-order bits. Canonical inclusion uses two clean high-order wires. -/
namespace OwfCommit.CanonicalFlagCoordinates

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PermutationTapeMachine.binary_succ from OwfCommit.Arguments.Permutations.PermutationTapeMachine

abbrev basis := NPFastBinary.binary

private theorem basis_succ (q : ℕ) (x : Bits (q+1)) :
    (basis (q+1) x).val = (basis q (Fin.tail x)).val + 2^q * (if x 0 then 1 else 0) := by
  simp only [NPFastBinary.binary_eq, OwfCommit.PermutationTapeMachine.binary_succ]

private def joinBits {t : ℕ} : (p : ℕ) → Bits p → Bits t → Bits (t+p)
  | 0, _, u => u
  | p+1, a, u => Fin.cons (a 0) (joinBits p (Fin.tail a) u)

private theorem joinBits_val {t : ℕ} (p : ℕ) (a : Bits p) (u : Bits t) :
    (basis (t+p) (joinBits p a u)).val = (basis p a).val * 2^t + (basis t u).val := by
  induction p with
  | zero => simp [joinBits]
  | succ p ih =>
    change (basis ((t+p)+1) (Fin.cons (a 0) (joinBits p (Fin.tail a) u))).val = _
    rw [basis_succ (t+p), basis_succ p, Fin.tail_cons, Fin.cons_zero, ih, pow_add]
    ring

private def hiIndex {p : ℕ} (t : ℕ) (i : Fin p) : Fin (t+p) := ⟨i.val, by omega⟩

private def loIndex {t : ℕ} (p : ℕ) (i : Fin t) : Fin (t+p) := ⟨p+i.val, by omega⟩

private theorem joinBits_hi {t : ℕ} (p : ℕ) (a : Bits p) (u : Bits t) (i : Fin p) :
    joinBits p a u (hiIndex t i) = a i := by
  induction p with
  | zero => exact i.elim0
  | succ p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have eq : hiIndex t j.succ = (hiIndex t j).succ := Fin.ext rfl
      rw [joinBits, eq, Fin.cons_succ]
      exact ih _ j

private theorem joinBits_lo {t : ℕ} (p : ℕ) (a : Bits p) (u : Bits t) (i : Fin t) :
    joinBits p a u (loIndex p i) = u i := by
  induction p with
  | zero =>
    have eq : loIndex 0 i = i := Fin.ext (Nat.zero_add _)
    rw [joinBits, eq]
  | succ p ih =>
    have eq : loIndex (p+1) i = (loIndex p i).succ := Fin.ext (by simp [loIndex]; omega)
    rw [joinBits, eq, Fin.cons_succ]
    exact ih _

private theorem basis_cast {a b : ℕ} (eq : a = b) (x : Bits b) :
    (basis a (fun i => x (Fin.cast eq i))).val = (basis b x).val := by
  subst b
  rfl

/-- The left word occupies the high-order bits in the common basis order. -/
theorem basis_append_val {p t : ℕ} (a : Bits p) (u : Bits t) :
    (basis (p+t) (Fin.append a u)).val = (basis p a).val * 2^t + (basis t u).val := by
  have together : Fin.append a u = fun i => joinBits p a u (Fin.cast (Nat.add_comm p t) i) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (joinBits_hi p a u j).symm
    · rw [Fin.append_right]
      exact (joinBits_lo p a u j).symm
  rw [together, basis_cast, joinBits_val]

theorem payloadFit {d p : ℕ} (fit : d ≤ 2^p) (t : ℕ) : d*2^t ≤ 2^(p+t) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ fit

/-- Decode a private basis index and its power-of-two workspace together. -/
theorem basis_product {d p t : ℕ} (fit : d ≤ 2^p) (a : Fin d) (u : Fin (2^t)) :
    (basis (p+t)).symm (Fin.castLEEmb (payloadFit fit t) (finProdFinEquiv (a,u))) =
      Fin.append ((basis p).symm (Fin.castLEEmb fit a)) ((basis t).symm u) := by
  apply (basis (p+t)).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply, basis_append_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change u.val + 2^t * a.val = a.val * 2^t + u.val
  ring

theorem capacity {d p : ℕ} (fit : d ≤ 2^p) (t : ℕ) : d*2^t ≤ 2^(p+t+2) :=
  (payloadFit fit t).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

def address {d p t : ℕ} (fit : d ≤ 2^p) : Fin (d*2^t) ↪ Fin (2^(p+t+2)) :=
  Fin.castLEEmb (capacity fit t)

def cleanBit (p t : ℕ) : Fin (p+t+2) := 0

def spareBit (p t : ℕ) : Fin (p+t+2) := (0 : Fin (p+t+1)).succ

def privateBit (p t : ℕ) (i : Fin p) : Fin (p+t+2) := ⟨2+i.val, by omega⟩

def workBit (p t : ℕ) (i : Fin t) : Fin (p+t+2) := ⟨p+2+i.val, by omega⟩

theorem workBit_injective (p t : ℕ) : Function.Injective (workBit p t) := by
  intro i j eq
  have h := congrArg Fin.val eq
  apply Fin.ext
  change p+2+i.val = p+2+j.val at h
  omega

def workspaceControls (p t : ℕ) : List (Fin (p+t+2)) := (List.finRange t).map (workBit p t)

theorem controls_nodup (p t : ℕ) : (cleanBit p t :: spareBit p t :: workspaceControls p t).Nodup := by
  have apart : cleanBit p t ≠ spareBit p t := by
    intro eq
    have h : 0 = 1 := congrArg Fin.val eq
    exact Nat.zero_ne_one h
  have first : cleanBit p t ∉ workspaceControls p t := by
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    have e : p+2+i.val = 0 := congrArg Fin.val eq
    omega
  have second : spareBit p t ∉ workspaceControls p t := by
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    have e : p+2+i.val = 1 := congrArg Fin.val eq
    omega
  exact List.nodup_cons.mpr ⟨by simp [apart, first],
    List.nodup_cons.mpr ⟨second, (List.nodup_finRange t).map (workBit_injective p t)⟩⟩

/-- Canonical inclusion prepends two zero bits to the decoded product. -/
theorem basis_address {d p t : ℕ} (fit : d ≤ 2^p) (a : Fin d) (u : Fin (2^t)) :
    (basis (p+t+2)).symm (address fit (finProdFinEquiv (a,u))) =
      Fin.cons false (Fin.cons false (Fin.append ((basis p).symm (Fin.castLEEmb fit a)) ((basis t).symm u))) := by
  apply (basis (p+t+2)).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply]
  simp only [basis_succ, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]
  rw [basis_append_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change u.val + 2^t * a.val = a.val * 2^t + u.val
  ring

theorem cleanBit_eq {d p t : ℕ} (fit : d ≤ 2^p) (j : Fin (d*2^t)) :
    (basis (p+t+2)).symm (address fit j) (cleanBit p t) = false := by
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [basis_address]
  rfl

theorem spareBit_eq {d p t : ℕ} (fit : d ≤ 2^p) (j : Fin (d*2^t)) :
    (basis (p+t+2)).symm (address fit j) (spareBit p t) = false := by
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [basis_address]
  rfl

theorem privateBit_eq {d p t : ℕ} (fit : d ≤ 2^p) (j : Fin (d*2^t)) (i : Fin p) :
    (basis (p+t+2)).symm (address fit j) (privateBit p t i) =
      (PermutationDecoder.binary p).symm (Fin.castLEEmb fit (finProdFinEquiv.symm j).1) i := by
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective j
  have eq : privateBit p t i = (Fin.castAdd t i).succ.succ := Fin.ext (by simp [privateBit]; omega)
  rw [basis_address, eq, Fin.cons_succ, Fin.cons_succ, Fin.append_left, Equiv.symm_apply_apply]
  exact congrArg (fun e : Bits p ≃ Fin (2^p) => e.symm (Fin.castLEEmb fit a) i) (NPFastBinary.binary_eq p)

theorem workBit_eq {d p t : ℕ} (fit : d ≤ 2^p) (j : Fin (d*2^t)) (i : Fin t) :
    (basis (p+t+2)).symm (address fit j) (workBit p t i) =
      (PermutationDecoder.binary t).symm (finProdFinEquiv.symm j).2 i := by
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective j
  have eq : workBit p t i = (Fin.natAdd p i).succ.succ := Fin.ext (by simp [workBit]; omega)
  rw [basis_address, eq, Fin.cons_succ, Fin.cons_succ, Fin.append_right, Equiv.symm_apply_apply]
  exact congrArg (fun e : Bits t ≃ Fin (2^t) => e.symm u i) (NPFastBinary.binary_eq t)

end OwfCommit.CanonicalFlagCoordinates
