import V19RoundGenerator
import V19RewindSubspaceError

/-! A second finite transducer can prepare the physical coordinates used by
the emitted rewind. The actual round prepares those coordinates, runs the
rewind, and returns to the canonical allocation with the literal adjoint. -/
namespace OwfCommit.V19GeneratedLayout

open GuessCircuitCost Matrix RewindCircuit SimulatorCost
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000
attribute [local irreducible] V19RoundGenerator.Compiler.result

inductive Layout (S : V19RoundGenerator.Compiler) where
  | canonical
  | generated (preparation : V19RoundGenerator.Compiler)
      (sameWidth : ∀ J, (preparation.result J).block.qubits = (S.result J).block.qubits)

private abbrev Word (q : ℕ) := List (V19FiniteGateSet.Address (2^q) × Bool)

private def atWidth {q r : ℕ} (same : q = r) (word : Word q) : Word r := same ▸ word

@[simp] private theorem atWidth_length {q r : ℕ} (same : q = r) (word : Word q) :
    (atWidth same word).length = word.length := by
  subst r
  rfl

private def appendCounted {α : Type} : List α → List α × ℕ → List α × ℕ
  | [], tail => tail
  | a::rest, tail =>
    let appended := appendCounted rest tail
    (a::appended.1, appended.2+1)

private def adjointCounted {α : Type} : List (α × Bool) → List (α × Bool) × ℕ → List (α × Bool) × ℕ
  | [], tail => tail
  | a::rest, tail => adjointCounted rest ((a.1,!a.2)::tail.1,tail.2+1)

private theorem appendCounted_eq {α : Type} (word : List α) (tail : List α × ℕ) :
    appendCounted word tail = (word ++ tail.1, tail.2 + word.length) := by
  induction word with
  | nil => simp [appendCounted]
  | cons a rest ih => simp [appendCounted,ih,Nat.add_assoc]

private theorem adjointCounted_eq {α : Type} (word : List (α × Bool)) (tail : List (α × Bool) × ℕ) :
    adjointCounted word tail = (word.reverse.map (fun a => (a.1,!a.2)) ++ tail.1, tail.2 + word.length) := by
  induction word generalizing tail with
  | nil => simp [adjointCounted]
  | cons a rest ih =>
    simp [adjointCounted,ih,List.reverse_cons,List.map_append,List.append_assoc]
    omega

private def sandwichData {α : Type} (prep main : List (α × Bool)) : List (α × Bool) × ℕ :=
  appendCounted prep (appendCounted main (adjointCounted prep ([],0)))

private theorem sandwichData_word {α : Type} (prep main : List (α × Bool)) :
    (sandwichData prep main).1 = prep ++ main ++ prep.reverse.map (fun s => (s.1,!s.2)) := by
  simp only [sandwichData,appendCounted_eq,adjointCounted_eq,List.append_nil,List.append_assoc]

private theorem sandwichData_visits {α : Type} (prep main : List (α × Bool)) :
    (sandwichData prep main).2 = 2*prep.length + main.length := by
  simp only [sandwichData,appendCounted_eq,adjointCounted_eq]
  omega

namespace Layout

variable {S : V19RoundGenerator.Compiler}

/-- The auxiliary compiler's forward gates are retained as concrete
addresses. The width equality changes only the instruction's type index. -/
def prepare (L : Layout S) (J : Round) : List (Step V19FiniteGateSet.gates (2^((S.result J).block.qubits))) :=
  match L with
  | .canonical => []
  | .generated T sameWidth => atWidth (sameWidth J) (T.result J).block.forward

private def assembledData (L : Layout S) (J : Round) : Word ((S.result J).block.qubits) × ℕ :=
  let main := (V19RoundGenerator.assembled (S.result J).block).word
  match L with
  | .canonical => (main,0)
  | .generated T sameWidth =>
    let layout := T.result J
    let prep := atWidth (sameWidth J) layout.block.forward
    let assembled := sandwichData prep main
    (assembled.1, (V19RoundInput.input J).length + layout.run.steps + layout.parserSteps +
      assembled.2 + 2*prep.length)

def word (L : Layout S) (J : Round) : List (Step V19FiniteGateSet.gates (2^((S.result J).block.qubits))) :=
  (L.assembledData J).1

def mainWord (S : V19RoundGenerator.Compiler) (J : Round) :
    List (Step V19FiniteGateSet.gates (2^((S.result J).block.qubits))) :=
  (V19RoundGenerator.assembled (S.result J).block).word

/-- Additional cost beyond the primary compiler's generation and five
passes. The same generated list is used in both layout passes. -/
def charge (L : Layout S) (J : Round) : ℕ := (L.assembledData J).2

@[simp] theorem prepare_canonical (J : Round) : (canonical : Layout S).prepare J = [] := rfl

@[simp] theorem charge_canonical (J : Round) : (canonical : Layout S).charge J = 0 := rfl

@[simp] theorem word_canonical (J : Round) : (canonical : Layout S).word J =
    (V19RoundGenerator.assembled (S.result J).block).word := rfl

theorem word_eq (L : Layout S) (J : Round) : L.word J =
    L.prepare J ++ mainWord S J ++ backward (L.prepare J) := by
  cases L with
  | canonical =>
    change mainWord S J = [] ++ mainWord S J ++ backward (G := V19FiniteGateSet.gates) []
    simp only [backward,List.reverse_nil,List.map_nil,List.nil_append,List.append_nil]
  | generated T sameWidth =>
    let p : Word ((S.result J).block.qubits) := atWidth (sameWidth J) (T.result J).block.forward
    let m : Word ((S.result J).block.qubits) := (V19RoundGenerator.assembled (S.result J).block).word
    change (sandwichData p m).1 = p ++ m ++ p.reverse.map (fun s => (s.1,!s.2))
    exact sandwichData_word p m

theorem word_length (L : Layout S) (J : Round) : (L.word J).length =
    (V19RoundGenerator.assembled (S.result J).block).word.length + 2*(L.prepare J).length := by
  change (L.word J).length = (mainWord S J).length + 2*(L.prepare J).length
  simp only [L.word_eq,List.length_append,backward,List.length_map,List.length_reverse]
  omega

theorem charge_generated (T : V19RoundGenerator.Compiler) (sameWidth : ∀ J,
    (T.result J).block.qubits = (S.result J).block.qubits) (J : Round) :
    (generated (S := S) T sameWidth).charge J =
      (V19RoundInput.input J).length + (T.result J).run.steps + (T.result J).parserSteps +
      4*(T.result J).block.forward.length + (V19RoundGenerator.assembled (S.result J).block).word.length := by
  simp only [charge,assembledData,sandwichData_visits]
  rw [atWidth_length (sameWidth J) (T.result J).block.forward]
  let raw := T.result J
  let read := (V19RoundInput.input J).length + raw.run.steps + raw.parserSteps
  let prep := raw.block.forward.length
  let main := (V19RoundGenerator.assembled (S.result J).block).word.length
  change read+(2*prep+main)+2*prep = read+4*prep+main
  omega

private theorem main_length_le_charge (J : Round) (o : V19RoundGenerator.Output) :
    (V19RoundGenerator.assembled o.block).word.length ≤ V19RoundGenerator.charge J o := by
  let F : Word o.block.qubits := o.block.forward
  let M : Word o.block.qubits := o.block.matchPhase
  let Z : Word o.block.qubits := o.block.zeroPhase
  change (V19UniformRewind.assembleData F M Z).1.length ≤ V19RoundGenerator.charge J o
  rw [V19UniformRewind.assembleData_word]
  simp only [List.length_append,List.length_map,List.length_reverse]
  change _ ≤ (V19RoundInput.input J).length + o.run.steps + o.parserSteps + o.block.qubits +
      (V19UniformRewind.assembleData F M Z).2 + (3*F.length+M.length+Z.length)
  omega

theorem charge_le (T : V19RoundGenerator.Compiler) (sameWidth : ∀ J,
    (T.result J).block.qubits = (S.result J).block.qubits) (J : Round) :
    (generated (S := S) T sameWidth).charge J ≤
      5*V19RoundGenerator.charge J (T.result J) + V19RoundGenerator.charge J (S.result J) := by
  rw [charge_generated]
  apply Nat.add_le_add _ (main_length_le_charge J (S.result J))
  simp only [V19RoundGenerator.charge,V19RoundGenerator.assembled]
  omega

theorem polynomial (L : Layout S) : ∃ a k : ℕ, ∀ J, L.charge J ≤ a*J.size^k := by
  cases L with
  | canonical => exact ⟨0,0,by simp⟩
  | generated T sameWidth =>
    obtain ⟨a,k,main⟩ := S.polynomial
    obtain ⟨b,l,layout⟩ := T.polynomial
    refine ⟨5*b+a,max l k,fun J => (charge_le T sameWidth J).trans ?_⟩
    have pos : 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]
    calc
      _ ≤ 5*(b*J.size^l) + a*J.size^k := Nat.add_le_add (Nat.mul_le_mul_left _ (layout J)) (main J)
      _ ≤ 5*(b*J.size^(max l k)) + a*J.size^(max l k) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _))))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _)))
      _ = _ := by ring

noncomputable section

open private OwfCommit.V19SZKApproximateWord.Substitution.norm_unitary_le_one from V19SZKApproximateWord
open private OwfCommit.V19RewindSubspaceError.left_contract from V19RewindSubspaceError

def inclusion (L : Layout S) (J : Round) {w : ℕ} (fit : w ≤ 2^((S.result J).block.qubits)) :
    Rect w (2^((S.result J).block.qubits)) :=
  run (G := V19FiniteGateSet.gates) (L.prepare J) * V19QubitSubspace.inclusion fit

@[simp] theorem inclusion_canonical (J : Round) {w : ℕ} (fit : w ≤ 2^((S.result J).block.qubits)) :
    (canonical : Layout S).inclusion J fit = V19QubitSubspace.inclusion fit := by
  simp [inclusion,run]

private theorem prepare_unitary (L : Layout S) (J : Round) :
    (run (G := V19FiniteGateSet.gates) (L.prepare J))ᴴ * run (G := V19FiniteGateSet.gates) (L.prepare J) = 1 :=
  Unitary.coe_star_mul_self (⟨_, mem_unitaryGroup_iff.mpr (run_unitary (G := V19FiniteGateSet.gates) (L.prepare J))⟩ :
    unitaryGroup (Fin (2^((S.result J).block.qubits))) ℂ)

@[simp] theorem gram (L : Layout S) (J : Round) {w : ℕ} (fit : w ≤ 2^((S.result J).block.qubits)) :
    (L.inclusion J fit)ᴴ * L.inclusion J fit = 1 := by
  rw [inclusion,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ (V19QubitSubspace.inclusion fit),
    prepare_unitary,Matrix.one_mul,V19QubitSubspace.gram]

/-- At the canonical input and output coordinates, the error is bounded by
the emitted rewind's error measured in the prepared coordinates. -/
theorem word_error (L : Layout S) (J : Round) {G : GateSet} {w : ℕ}
    (fit : w ≤ 2^((S.result J).block.qubits)) (ideal : List (Step G w)) :
    V19RewindSubspaceError.error (H := V19FiniteGateSet.gates) (V19QubitSubspace.inclusion fit) (L.word J) ideal ≤
    V19RewindSubspaceError.error (H := V19FiniteGateSet.gates) (L.inclusion J fit)
      (V19RoundGenerator.assembled (S.result J).block).word ideal := by
  let U := run (G := V19FiniteGateSet.gates) (L.prepare J)
  let E := V19QubitSubspace.inclusion fit
  let V := run (mainWord S J)
  have cancellation : Uᴴ * U = 1 := L.prepare_unitary J
  have equality : run (G := V19FiniteGateSet.gates) (L.word J) * E - E * run ideal =
      Uᴴ * (V * (U*E) - (U*E) * run ideal) := by
    rw [L.word_eq]
    simp only [run_append,run_backward]
    change (Uᴴ * (V * U)) * E - E * run ideal = _
    simp only [Matrix.mul_sub,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U (E * run ideal),cancellation,Matrix.one_mul]
  unfold V19RewindSubspaceError.error
  change ‖run (G := V19FiniteGateSet.gates) (L.word J) * E - E * run ideal‖ ≤ ‖V * (U*E) - (U*E) * run ideal‖
  rw [equality]
  apply OwfCommit.V19RewindSubspaceError.left_contract
  rw [Matrix.l2_opNorm_conjTranspose]
  exact OwfCommit.V19SZKApproximateWord.Substitution.norm_unitary_le_one U
    (run_unitary (G := V19FiniteGateSet.gates) (L.prepare J))

end
end Layout
end OwfCommit.V19GeneratedLayout
