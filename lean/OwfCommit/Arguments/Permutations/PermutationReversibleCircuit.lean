import OwfCommit.Arguments.Permutations.PermutationGateWord
import OwfCommit.Simulation.SimulatorCost
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Lift the addressed comparison word to the simulator's unitary gate language. -/

namespace OwfCommit.PermutationReversibleCircuit

open Matrix PermutationGateWord

abbrev Scratch (w : ℕ) := Bits (5*w)
abbrev State (d w : ℕ) := Fin d × Bits w × Bits w × Scratch w
abbrev dimension (d w : ℕ) := d * (2^w * (2^w * 2^(5*w)))

def coordinates (d w : ℕ) : State d w ≃ Fin (dimension d w) :=
  let binary := PermutationDecoder.binary
  let right := (Equiv.prodCongr (binary w) (binary (5*w))).trans finProdFinEquiv
  let words := (Equiv.prodCongr (binary w) right).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl _) words).trans finProdFinEquiv

def extend {m : ℕ} (memory : Bits m) (j : ℕ) : Bool :=
  if h : j < m then memory ⟨j,h⟩ else false

def restrict {m : ℕ} (memory : ℕ → Bool) : Bits m := fun j => memory j.val

@[simp] private theorem restrict_extend {m : ℕ} (memory : Bits m) : restrict (extend memory) = memory := by
  funext j
  simp [restrict, extend, j.isLt]

private theorem extend_restrict {m : ℕ} (memory : ℕ → Bool) (h : ∀ j, m ≤ j → memory j = false) :
    extend (m := m) (restrict memory) = memory := by
  funext j
  by_cases hj : j < m
  · simp [extend, restrict, hj]
  · simp [extend, hj, h j (Nat.le_of_not_gt hj)]

abbrev LocalGate (w : ℕ) := {g : Instruction w // g.target < 5*w ∧ g.target ∉ g.gate.scratchRegisters}

private theorem step_extends {w : ℕ} (g : LocalGate w) (left right : Bits w) (memory : Scratch w) :
    extend (m := 5*w) (restrict (stepXor left right (extend memory) g.val)) =
      stepXor left right (extend memory) g.val := by
  apply extend_restrict
  intro j hj
  have bound := g.property.1
  have ne : j ≠ g.val.target := by omega
  simp [stepXor, Function.update_of_ne ne, extend, Nat.not_lt.mpr hj]

/-- Each instruction is a fixed truth table on its addressed wires. Its
permutation fixes the private register and both input words. -/
def permutation (d : ℕ) {w : ℕ} (g : LocalGate w) : Equiv.Perm (State d w) :=
  Function.Involutive.toPerm (fun x =>
    (x.1, x.2.1, x.2.2.1, restrict (stepXor x.2.1 x.2.2.1 (extend x.2.2.2) g.val))) (by
      rintro ⟨data,left,right,memory⟩
      change (data, left, right, restrict (stepXor left right
        (extend (m := 5*w) (restrict (stepXor left right (extend memory) g.val))) g.val)) =
        (data, left, right, memory)
      rw [step_extends]
      have twice := stepXor_involutive left right g.val g.property.2 (extend memory)
      change stepXor left right (stepXor left right (extend memory) g.val) g.val = extend memory at twice
      rw [twice, restrict_extend])

structure Addressed (dim : ℕ) where
  privateDim : ℕ
  width : ℕ
  code : LocalGate width
  dimension_eq : dimension privateDim width = dim

private def Addressed.perm {dim : ℕ} (op : Addressed dim) : Equiv.Perm (Fin dim) :=
  ((coordinates op.privateDim op.width).trans (finCongr op.dimension_eq)).permCongr
    (permutation op.privateDim op.code)

noncomputable def gateSet : SimulatorCost.GateSet where
  Instruction := Addressed
  gate op := ⟨(op.perm⁻¹).permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr (by
    change ((op.perm⁻¹).permMatrix ℂ)ᴴ * (op.perm⁻¹).permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one])⟩

def localWord (w : ℕ) : List (LocalGate w) :=
  (word w).attachWith _ (emit_safe id)

def instruction (d : ℕ) {w : ℕ} (g : LocalGate w) : SimulatorCost.Step gateSet (dimension d w) :=
  (⟨d,w,g,rfl⟩, false)

/-- The same chronological comparison word in the simulator gate language.
The compiler uses only the public register sizes and wire addresses. -/
def gateWord (d w : ℕ) : List (SimulatorCost.Step gateSet (dimension d w)) :=
  (localWord w).map (instruction d)

theorem gateWord_length (d w : ℕ) : (gateWord d w).length = 5*w := by
  simp [gateWord, localWord, word]

private def gatePermutation (d : ℕ) {w : ℕ} : List (LocalGate w) → Equiv.Perm (State d w)
  | [] => 1
  | g :: rest => gatePermutation d rest * permutation d g

private theorem run_eq_matrix (d w : ℕ) (code : List (LocalGate w)) :
    SimulatorCost.run (code.map (instruction d)) =
      (((coordinates d w).permCongr (gatePermutation d code))⁻¹).permMatrix ℂ := by
  induction code with
  | nil =>
    change 1 = (((coordinates d w).permCongrHom 1)⁻¹).permMatrix ℂ
    rw [map_one, inv_one, Matrix.permMatrix_one]
  | cons g rest ih =>
    rw [List.map_cons, SimulatorCost.run, ih]
    change _ * (((coordinates d w).permCongr (permutation d g))⁻¹).permMatrix ℂ = _
    rw [← Matrix.permMatrix_mul, gatePermutation, Equiv.permCongr_mul, _root_.mul_inv_rev]

private theorem gatePermutation_apply (d w : ℕ) (code : List (LocalGate w)) (data : Fin d)
    (left right : Bits w) (memory : Scratch w) :
    gatePermutation d code (data,left,right,memory) =
      (data,left,right,restrict (executeXor left right (extend memory) (code.map Subtype.val))) := by
  induction code generalizing memory with
  | nil => simp [gatePermutation, executeXor]
  | cons g rest ih =>
    rw [gatePermutation, Equiv.Perm.mul_apply]
    change gatePermutation d rest (data,left,right,restrict (stepXor left right (extend memory) g.val)) = _
    rw [ih, step_extends]
    rfl

private theorem localWord_val (w : ℕ) : (localWord w).map Subtype.val = word w := by
  exact List.unattach_attachWith

/-- The initialized tape comparison gate word transforms the basis column
into the state labeled by the reversible Boolean computation. -/
theorem gateWord_basis (d w : ℕ) (data : Fin d) (left right : Bits w) (memory : Scratch w)
    (row : State d w) :
    SimulatorCost.run (gateWord d w) (coordinates d w row) (coordinates d w (data,left,right,memory)) =
      if row = (data,left,right,restrict (executeXor left right (extend memory) (word w))) then 1 else 0 := by
  rw [gateWord, run_eq_matrix]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
  congr 1
  apply propext
  let σ := (coordinates d w).permCongr (gatePermutation d (localWord w))
  change σ.symm (coordinates d w row) = coordinates d w (data,left,right,memory) ↔ _
  rw [Equiv.symm_apply_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply, gatePermutation_apply,
    localWord_val, (coordinates d w).injective.eq_iff]

private theorem execute_bounded {w : ℕ} (code : List (Instruction w)) (left right : Bits w)
    (mem : ℕ → Bool) (j : ℕ) (h : ∀ g ∈ code, j ≠ g.target) :
    executeXor left right mem code j = mem j := by
  induction code generalizing mem with
  | nil => rfl
  | cons g rest ih =>
    change executeXor left right (stepXor left right mem g) rest j = mem j
    rw [ih _ (fun cmd hc => h cmd (List.mem_cons_of_mem g hc))]
    exact Function.update_of_ne (h g (List.mem_cons_self ..)) _ _

private theorem extend_after_word (w : ℕ) (left right : Bits w) (mem : Scratch w) :
    extend (m := 5*w) (restrict (executeXor left right (extend mem) (word w))) =
      executeXor left right (extend mem) (word w) := by
  apply extend_restrict
  intro j hj
  rw [execute_bounded, extend, dite_eq_right (Nat.not_lt.mpr hj)]
  intro g hg
  have := (emit_safe id g hg).1
  omega

def outputBit {d w : ℕ} (state : State d w) : Bool :=
  read state.2.1 state.2.2.1 (extend state.2.2.2) (output w)

def blank : Scratch w := fun _ => false

/-- In the basis row produced by the rank comparison, its output wire
holds the acceptance predicate even when the rank register is empty. -/
theorem rank_output (h d : ℕ) (data : Fin d) (tape : PermutationTapeMachine.Trial h) :
    let limit := PermutationTapeMachine.limit h
    let w := PermutationTapeMachine.width h
    outputBit (d := d) (w := w)
      (data, tape, limit, restrict (executeXor tape limit (extend (blank (w := w))) (word w))) = true ↔
        (PermutationDecoder.binary w tape).val < h.factorial := by
  dsimp only [outputBit]
  rw [extend_after_word]
  have zeros : extend (blank (w := PermutationTapeMachine.width h)) = fun _ => false := by
    funext j
    simp [extend, blank]
  rw [zeros, word_reversible_correct, PermutationTapeMachine.accept_correct]

/-- The bit produced by the actual forward word is the flag consumed by the
sampler's reversible compute-copy-uncompute procedure. -/
theorem rank_gate_flag (h d : ℕ) (data : Fin d) (tape : PermutationTapeMachine.Trial h)
    (flag : Bool) :
    let limit := PermutationTapeMachine.limit h
    let w := PermutationTapeMachine.width h
    (copyComparison tape limit (fun _ => false) flag).1 = xor flag (outputBit (d := d) (w := w)
      (data, tape, limit, restrict (executeXor tape limit (extend (blank (w := w))) (word w)))) := by
  dsimp only [outputBit]
  rw [extend_after_word]
  have zeros : extend (blank (w := PermutationTapeMachine.width h)) = fun _ => false := by
    funext j
    simp [extend, blank]
  rw [zeros, word_reversible_correct, copyComparison_correct]

end OwfCommit.PermutationReversibleCircuit
