import OwfCommit.Arguments.Verification.NetBase

/-! Keep all certificate addresses unchanged. A gate occupies a consecutive
block of NAND and constant wires, and its last wire carries the gate value. -/
namespace OwfCommit.VerifierNetwork

variable {κ ρ : Type} {f : Rule κ ρ} (T : Template f) (N : Network κ ρ)

def size : ℕ := N.width + (N.last+1)*(T.last+1) - 1

def loc (i j : ℕ) : ℕ := N.width + i*(T.last+1) + j

def gate (t : ℕ) : ℕ := (t-N.width)/(T.last+1)
def slot (t : ℕ) : ℕ := (t-N.width)%(T.last+1)

def wire (z : ℕ) : ℕ :=
  if z < N.width then z else loc T N (z-N.width) T.last

def addr (i : ℕ) : Source ρ → ℕ
  | .inl p => wire T N (N.port i p)
  | .inr j => loc T N i j

/-- A constant gate may contain arbitrary unused reference fields. -/
def pin (i : ℕ) (s : Source ρ) : Fin (size T N + 1) :=
  ⟨min (addr T N i s) (size T N),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem size_eq : size T N = loc T N N.last T.last := by
  unfold size loc
  rw [Nat.succ_mul]
  omega

theorem width_le : N.width ≤ size T N := by
  rw [size_eq]
  unfold loc
  omega

theorem gate_le (t : Fin (size T N + 1)) : gate T N t.val ≤ N.last := by
  have large : 0 < (N.last+1)*(T.last+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have small := t.isLt
  unfold size at small
  unfold gate
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  change t.val - N.width < (N.last+1)*(T.last+1)
  omega

theorem slot_le (t : ℕ) : slot T N t ≤ T.last :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem loc_gate_slot {t : ℕ} (h : N.width ≤ t) :
    loc T N (gate T N t) (slot T N t) = t := by
  unfold loc gate slot
  rw [Nat.add_assoc,Nat.mul_comm,Nat.div_add_mod,Nat.add_sub_of_le h]

private theorem wire_before {z i : ℕ} (h : z < N.width + i) :
    wire T N z < loc T N i 0 := by
  unfold wire loc
  split
  · omega
  · have hi : z - N.width + 1 ≤ i := by omega
    have mult := Nat.mul_le_mul_right (T.last+1) hi
    rw [Nat.succ_mul] at mult
    omega

private theorem addr_before {i j : ℕ} {s : Source ρ} (hi : i ≤ N.last) (hs : prior j s) :
    addr T N i s < loc T N i j := by
  cases s with
  | inl p =>
    have earlier := wire_before T N (N.earlier i hi p)
    rw [addr]
    unfold loc at earlier ⊢
    omega
  | inr k =>
    change k < j at hs
    exact Nat.add_lt_add_left hs _

private theorem pin_before (t : Fin (size T N + 1)) (ht : N.width ≤ t.val)
    {s : Source ρ} (hs : prior (slot T N t.val) s) :
    (pin T N (gate T N t.val) s).val < t.val := by
  have h := addr_before T N (gate_le T N t) hs
  rw [loc_gate_slot T N ht] at h
  exact lt_of_le_of_lt (min_le_left ..) h

def circuit : CircuitNP.Circuit (size T N) where
  width := N.width
  positive := N.positive
  bound := width_le T N
  nand t := T.nand (N.kind (gate T N t.val)) (slot T N t.val)
  constant t := T.bit (N.kind (gate T N t.val)) (slot T N t.val)
  left t := pin T N (gate T N t.val) (T.left (N.kind (gate T N t.val)) (slot T N t.val))
  right t := pin T N (gate T N t.val) (T.right (N.kind (gate T N t.val)) (slot T N t.val))
  earlier t ht enabled := by
    obtain ⟨hl,hr⟩ := T.earlier (N.kind (gate T N t.val)) _ (slot_le T N t.val) enabled
    exact ⟨pin_before T N t ht hl,pin_before T N t ht hr⟩

end OwfCommit.VerifierNetwork
