import OwfCommit.Arguments.Provers.FastBinary
import OwfCommit.Simulation.Implementation.PhaseColumns
import OwfCommit.Simulation.Implementation.PhaseAngles
import OwfCommit.Simulation.Implementation.PhaseToggle

/-!
# A finite gate alphabet on addressed qubits

The alphabet consists of Hadamard, T, X, CNOT and Toffoli gates and their adjoints. Wire
numbers are operands of the instruction. A valid instruction on `q` qubits denotes a
unitary matrix of dimension `2^q`.
-/
namespace OwfCommit.FiniteGateSet

open Matrix SimulatorCost
open scoped Kronecker

/-- A gate with natural-number addresses, before checking the register width. -/
inductive Raw where
  | h (wire : ℕ)
  | t (wire : ℕ)
  | x (wire : ℕ)
  | cnot (control target : ℕ)
  | toffoli (first second target : ℕ)
  deriving DecidableEq, Repr

/-- An instruction may request the adjoint of the selected gate. -/
structure RawStep where
  gate : Raw
  inverse : Bool := false
  deriving DecidableEq, Repr

/-- Each wire lies in the register. In a gate with several operands, the addresses are
pairwise distinct. -/
inductive Local (q : ℕ) where
  | h (wire : Fin q)
  | t (wire : Fin q)
  | x (wire : Fin q)
  | cnot (control target : Fin q) (distinct : control ≠ target)
  | toffoli (first second target : Fin q)
      (separate : first ≠ second) (firstTarget : first ≠ target) (secondTarget : second ≠ target)

def Local.raw {q : ℕ} : Local q → Raw
  | .h i => .h i.val
  | .t i => .t i.val
  | .x i => .x i.val
  | .cnot c dst _ => .cnot c.val dst.val
  | .toffoli a b dst _ _ _ => .toffoli a.val b.val dst.val

/-- A finite opcode followed by its natural wire addresses. -/
def Raw.fields : Raw → List ℕ
  | .h i => [0,i]
  | .t i => [1,i]
  | .x i => [2,i]
  | .cnot c dst => [3,c,dst]
  | .toffoli a b dst => [4,a,b,dst]

def Raw.parse : List ℕ → Option Raw
  | [0,i] => some (.h i)
  | [1,i] => some (.t i)
  | [2,i] => some (.x i)
  | [3,c,dst] => some (.cnot c dst)
  | [4,a,b,dst] => some (.toffoli a b dst)
  | _ => none

@[simp] theorem Raw.parse_fields (g : Raw) : Raw.parse g.fields = some g := by cases g <;> rfl

def RawStep.fields (s : RawStep) : List ℕ := (if s.inverse then 1 else 0) :: s.gate.fields

def RawStep.parse : List ℕ → Option RawStep
  | 0 :: fields => (Raw.parse fields).map fun g => ⟨g,false⟩
  | 1 :: fields => (Raw.parse fields).map fun g => ⟨g,true⟩
  | _ => none

@[simp] theorem RawStep.parse_fields (s : RawStep) : RawStep.parse s.fields = some s := by
  obtain ⟨g,b⟩ := s
  cases b <;> simp [RawStep.fields, RawStep.parse]

private def wire (q x : ℕ) : Option (Fin q) := if h : x < q then some ⟨x,h⟩ else none

/-- Reject out-of-range addresses and repeated wires in a controlled gate. -/
def decode (q : ℕ) : Raw → Option (Local q)
  | .h i => (wire q i).map Local.h
  | .t i => (wire q i).map Local.t
  | .x i => (wire q i).map Local.x
  | .cnot c dst => do
    let c ← wire q c
    let dst ← wire q dst
    if h : c ≠ dst then some (.cnot c dst h) else none
  | .toffoli a b dst => do
    let a ← wire q a
    let b ← wire q b
    let dst ← wire q dst
    if h : a ≠ b ∧ a ≠ dst ∧ b ≠ dst then some (.toffoli a b dst h.1 h.2.1 h.2.2) else none

def Raw.valid (q : ℕ) (g : Raw) : Bool := (decode q g).isSome

@[simp] theorem Raw.valid_h (q i : ℕ) : (Raw.h i).valid q = decide (i < q) := by
  by_cases hi : i < q <;> simp [Raw.valid, decode, wire, hi]

@[simp] theorem Raw.valid_t (q i : ℕ) : (Raw.t i).valid q = decide (i < q) := by
  by_cases hi : i < q <;> simp [Raw.valid, decode, wire, hi]

@[simp] theorem Raw.valid_x (q i : ℕ) : (Raw.x i).valid q = decide (i < q) := by
  by_cases hi : i < q <;> simp [Raw.valid, decode, wire, hi]

@[simp] theorem Raw.valid_cnot (q c dst : ℕ) :
    (Raw.cnot c dst).valid q = decide (c < q ∧ dst < q ∧ c ≠ dst) := by
  by_cases hc : c < q <;> by_cases hd : dst < q <;> by_cases ne : c = dst <;>
    simp [Raw.valid, decode, wire, hc, hd, ne]

@[simp] theorem Raw.valid_toffoli (q a b dst : ℕ) :
    (Raw.toffoli a b dst).valid q = decide (a < q ∧ b < q ∧ dst < q ∧ a ≠ b ∧ a ≠ dst ∧ b ≠ dst) := by
  by_cases ha : a < q <;> by_cases hb : b < q <;> by_cases hd : dst < q <;>
    simp [Raw.valid, decode, wire, ha, hb, hd]
  by_cases ne : a ≠ b ∧ a ≠ dst ∧ b ≠ dst <;> simp [ne]
  tauto

@[simp] theorem decode_raw {q : ℕ} (g : Local q) : decode q g.raw = some g := by
  cases g with
  | h i => simp [decode, Local.raw, wire, i.isLt]
  | t i => simp [decode, Local.raw, wire, i.isLt]
  | x i => simp [decode, Local.raw, wire, i.isLt]
  | cnot c t ne => simp [decode, Local.raw, wire, c.isLt, t.isLt, ne]
  | toffoli a b dst ab aTarget bTarget =>
    simp [decode, Local.raw, wire, a.isLt, b.isLt, dst.isLt, ab, aTarget, bTarget]

theorem raw_of_decode {q : ℕ} {r : Raw} {g : Local q} (h : decode q r = some g) : g.raw = r := by
  cases r with
  | h i => by_cases hi : i < q <;> simp [decode,wire,hi] at h; subst g; rfl
  | t i => by_cases hi : i < q <;> simp [decode,wire,hi] at h; subst g; rfl
  | x i => by_cases hi : i < q <;> simp [decode,wire,hi] at h; subst g; rfl
  | cnot c t =>
    by_cases hc : c < q <;> by_cases ht : t < q <;> simp [decode, wire, hc, ht] at h
    obtain ⟨_,rfl⟩ := h
    rfl
  | toffoli a b t =>
    by_cases ha : a < q <;> by_cases hb : b < q <;> by_cases ht : t < q <;>
      simp [decode, wire, ha, hb, ht] at h
    obtain ⟨_,rfl⟩ := h
    rfl

abbrev basis := NPFastBinary.binary

noncomputable section

def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem scale_square : invSqrtTwo * invSqrtTwo = (1 / 2 : ℂ) := by
  have root : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  change ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℂ)
  push_cast
  rw [← mul_inv, ← Complex.ofReal_mul, root]
  norm_num

def hMatrix : Matrix Bool Bool ℂ := fun i j => if i && j then -invSqrtTwo else invSqrtTwo

private theorem hMatrix_adjoint : hMatrixᴴ = hMatrix := by
  ext i j : 1
  cases i <;> cases j <;> simp [hMatrix, invSqrtTwo, Matrix.conjTranspose_apply]

private theorem hMatrix_unitary : hMatrix * hMatrixᴴ = 1 := by
  rw [hMatrix_adjoint]
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_bool]
  cases i <;> cases j <;> norm_num [hMatrix, Matrix.one_apply, scale_square]

/-- Separate one addressed bit from all its unchanged spectator bits. -/
def splitWire {q : ℕ} (i : Fin q) : Fin (2^q) ≃ Bool × ({j : Fin q // j ≠ i} → Bool) :=
  (basis q).symm.trans (Equiv.funSplitAt i Bool)

def hadamard {q : ℕ} (i : Fin q) : unitaryGroup (Fin (2^q)) ℂ := by
  let E := splitWire i
  let I : Matrix ({j : Fin q // j ≠ i} → Bool) ({j : Fin q // j ≠ i} → Bool) ℂ := 1
  refine ⟨(hMatrix ⊗ₖ I).submatrix E E, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change (hMatrix ⊗ₖ I).submatrix E E * ((hMatrix ⊗ₖ I).submatrix E E)ᴴ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hMatrix_unitary,
    show Iᴴ = I from Matrix.conjTranspose_one, show I * I = I from Matrix.one_mul _,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem h_entry {q : ℕ} (i : Fin q) (after before : Bits q) :
    (hadamard i).val (basis q after) (basis q before) =
      if ∀ j : {j : Fin q // j ≠ i}, after j.val = before j.val then hMatrix (after i) (before i) else 0 := by
  classical
  have eq : ((fun j : {j : Fin q // j ≠ i} => after j.val) = fun j => before j.val) ↔
      ∀ j : {j : Fin q // j ≠ i}, after j.val = before j.val := funext_iff
  simp [hadamard, splitWire, Equiv.funSplitAt, Matrix.kroneckerMap_apply, Matrix.one_apply, eq]

@[simp] theorem hadamard_adjoint {q : ℕ} (i : Fin q) : (hadamard i).valᴴ = (hadamard i).val := by
  change ((hMatrix ⊗ₖ (1 : Matrix ({j : Fin q // j ≠ i} → Bool) _ ℂ)).submatrix
    (splitWire i) (splitWire i))ᴴ = _
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, hMatrix_adjoint, Matrix.conjTranspose_one]
  rfl

def tFactor {q : ℕ} (i : Fin q) (word : Bits q) : ℂ :=
  if word i then SZKPhaseAngles.angle 1 else 1

def phaseT {q : ℕ} (i : Fin q) : unitaryGroup (Fin (2^q)) ℂ :=
  SZKPhaseColumns.columnUnitary (Equiv.refl _) (fun j => tFactor i ((basis q).symm j)) (by
    intro j
    unfold tFactor
    split
    · exact SZKPhaseAngles.angle_unit 1
    · simp)

theorem t_entry {q : ℕ} (i : Fin q) (after before : Bits q) :
    (phaseT i).val (basis q after) (basis q before) = if after = before then tFactor i before else 0 := by
  simp [phaseT, SZKPhaseColumns.columnUnitary, SZKPhaseColumns.column]

theorem t_adjoint_entry {q : ℕ} (i : Fin q) (after before : Bits q) :
    (phaseT i).valᴴ (basis q after) (basis q before) =
      if after = before then star (tFactor i before) else 0 := by
  by_cases eq : after = before
  · subst after
    simp [Matrix.conjTranspose_apply, t_entry]
  · simp [Matrix.conjTranspose_apply, t_entry, eq, Ne.symm eq]

def flipPerm {q : ℕ} (g : SZKPhaseToggle.Toggle (Fin q)) : Equiv.Perm (Fin (2^q)) :=
  (basis q).permCongr (Function.Involutive.toPerm g.apply g.involutive)

def reversible {q : ℕ} (g : SZKPhaseToggle.Toggle (Fin q)) : unitaryGroup (Fin (2^q)) ℂ :=
  SZKPhaseColumns.columnUnitary (flipPerm g) (fun _ => 1) (fun _ => by simp)

theorem reversible_entry {q : ℕ} (g : SZKPhaseToggle.Toggle (Fin q)) (after before : Bits q) :
    (reversible g).val (basis q after) (basis q before) = if after = g.apply before then 1 else 0 := by
  simp [reversible, flipPerm, Equiv.permCongr_apply, SZKPhaseColumns.columnUnitary,
    SZKPhaseColumns.column, Function.Involutive.toPerm]

@[simp] theorem reversible_adjoint {q : ℕ} (g : SZKPhaseToggle.Toggle (Fin q)) :
    (reversible g).valᴴ = (reversible g).val := by
  have eq : (flipPerm g).symm = flipPerm g := by
    ext j
    rfl
  change (SZKPhaseColumns.column (flipPerm g) (fun _ => 1))ᴴ = _
  rw [SZKPhaseColumns.column_adjoint, eq]
  simp [reversible, SZKPhaseColumns.columnUnitary]

def xToggle {q : ℕ} (i : Fin q) : SZKPhaseToggle.Toggle (Fin q) := ⟨[],i,by simp,by simp⟩

def cxToggle {q : ℕ} (c t : Fin q) (ne : c ≠ t) : SZKPhaseToggle.Toggle (Fin q) :=
  ⟨[c],t,by simp,by simp [ne.symm]⟩

def ccxToggle {q : ℕ} (a b t : Fin q) (aTarget : a ≠ t) (bTarget : b ≠ t) : SZKPhaseToggle.Toggle (Fin q) :=
  ⟨[a,b],t,by simp,by simp [aTarget.symm, bTarget.symm]⟩

/-- Act on the addressed wires and leave every other qubit alone. -/
def Local.denote {q : ℕ} : Local q → unitaryGroup (Fin (2^q)) ℂ
  | .h i => hadamard i
  | .t i => phaseT i
  | .x i => reversible (xToggle i)
  | .cnot c dst hne => reversible (cxToggle c dst hne)
  | .toffoli a b dst _ aTarget bTarget => reversible (ccxToggle a b dst aTarget bTarget)

theorem x_entry {q : ℕ} (i : Fin q) (after before : Bits q) :
    (Local.denote (.x i)).val (basis q after) (basis q before) =
      if after = Function.update before i (!before i) then 1 else 0 := by
  simp [Local.denote, reversible_entry, xToggle, SZKPhaseToggle.Toggle.apply,
    SZKPhaseToggle.update]

theorem cnot_entry {q : ℕ} (c t : Fin q) (ne : c ≠ t) (after before : Bits q) :
    (Local.denote (.cnot c t ne)).val (basis q after) (basis q before) =
      if after = Function.update before t (xor (before t) (before c)) then 1 else 0 := by
  simp [Local.denote, reversible_entry, cxToggle, SZKPhaseToggle.Toggle.apply,
    SZKPhaseToggle.update]

theorem toffoli_entry {q : ℕ} (a b t : Fin q) (ab : a ≠ b) (aTarget : a ≠ t) (bTarget : b ≠ t)
    (after before : Bits q) :
    (Local.denote (.toffoli a b t ab aTarget bTarget)).val (basis q after) (basis q before) =
      if after = Function.update before t (xor (before t) (before a && before b)) then 1 else 0 := by
  simp [Local.denote, reversible_entry, ccxToggle, SZKPhaseToggle.Toggle.apply,
    SZKPhaseToggle.update]

end

/-- An addressed gate carries a qubit count and a proof that `2^qubits = d`. -/
structure Address (d : ℕ) where
  qubits : ℕ
  dim : 2^qubits = d
  command : Local qubits

/-- The gate set used by the physical circuit interpreter at every register width. -/
noncomputable def gates : GateSet where
  Instruction := Address
  gate a := a.dim ▸ a.command.denote

def stepOf {q : ℕ} (g : Local q) (inverse : Bool := false) : Step gates (2^q) :=
  (⟨q,rfl,g⟩,inverse)

/-- Check the wire addresses and preserve the adjoint flag. -/
def decodeStep (q : ℕ) (s : RawStep) : Option (Step gates (2^q)) :=
  (decode q s.gate).map (fun g => stepOf g s.inverse)

@[simp] theorem decodeStep_raw {q : ℕ} (g : Local q) (inverse : Bool) :
    decodeStep q ⟨g.raw,inverse⟩ = some (stepOf g inverse) := by simp [decodeStep]

@[simp] theorem step_forward {q : ℕ} (g : Local q) : step (stepOf g false) = g.denote.val := rfl

@[simp] theorem step_inverse {q : ℕ} (g : Local q) : step (stepOf g true) = g.denote.valᴴ := rfl

/-- Toggling the adjoint flag after a step reverses it on the full register. -/
theorem inverse_cancel {q : ℕ} (g : Local q) (inverse : Bool) :
    step (stepOf g (!inverse)) * step (stepOf g inverse) = 1 := by
  cases inverse
  · exact Unitary.coe_star_mul_self g.denote
  · exact Unitary.coe_mul_star_self g.denote

end OwfCommit.FiniteGateSet
