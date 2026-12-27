import OwfCommit.Circuits.Ancillas.Action

/-!
# A unique history when both private and work widths are zero

At width zero there are no wire addresses. Only deterministic NAND
assignments can change the blank history. Every other path vanishes even
without validity. For a valid program, completeness then forces the surviving
path to act as the identity.
-/
namespace OwfCommit.FreshAncilla.Coin

open ClassicalInteraction ProverInstruments Matrix
open CircuitDefer (Program Valid Op Source path start advance blank enabled selected)
open CircuitContinuation (Report)
open FiniteGateSet (basis Local)
open OpeningControlledGate (Word)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2600

variable {s : ℕ}

private theorem no_local (g : Local 0) : False := by
  cases g with
  | h i | t i | x i | cnot i _ _ | toffoli i _ _ _ _ _ => exact Fin.elim0 i

theorem empty_word (w : Word 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons a t =>
    obtain ⟨⟨k,h,g⟩,b⟩ := a
    obtain rfl : k = 0 := Nat.pow_right_injective Nat.one_lt_two h
    exact (no_local g).elim

def advanceBits (h : Bits s) : Op 0 s → Bits s
  | .gates _ _ => h
  | .save _ (.measure i) => Fin.elim0 i
  | .save j (.nand a b _ _) => Function.update h j (!(h a && h b))

def history (A : Program 0 s) := A.foldl advanceBits (blank s)

theorem history_append (A : Program 0 s) (a : Op 0 s) :
    history (A ++ [a]) = advanceBits (history A) a := by
  rw [history,List.foldl_append]
  rfl

private theorem path_append (A : Program 0 s) (a : Op 0 s) (h : Bits s) :
    path (A ++ [a]) h = a.kraus h * path A (a.previous h) := by
  rw [path,List.foldl_append]
  rfl

private theorem kraus_values (a : Op 0 s) (h : Bits s) :
    a.kraus h = 0 ∨ a.kraus h = 1 := by
  cases a with
  | gates c w =>
    right
    rw [Op.kraus,empty_word (enabled h c w)]
    rfl
  | save j src =>
    cases src with
    | measure i => exact Fin.elim0 i
    | nand a b ha hb =>
      rw [Op.kraus,Source.effect]
      split <;> simp

theorem path_values (A : Program 0 s) (h : Bits s) :
    path A h = 0 ∨ path A h = 1 := by
  induction A using List.reverseRecOn generalizing h with
  | nil =>
    change (if h = blank s then (1 : Operator (2^0)) else 0) = 0 ∨
      (if h = blank s then (1 : Operator (2^0)) else 0) = 1
    split <;> simp
  | append_singleton A a ih =>
    rw [path_append]
    rcases kraus_values a h with e | e
    · exact Or.inl (by rw [e,Matrix.zero_mul])
    · rw [e,Matrix.one_mul]
      exact ih _

theorem path_outside (A : Program 0 s) (h : Bits s) (ne : h ≠ history A) :
    path A h = 0 := by
  induction A using List.reverseRecOn generalizing h with
  | nil => exact ite_eq_right ne
  | append_singleton A op ih =>
    rw [path_append]
    rw [history_append] at ne
    by_cases p : op.previous h = history A
    · cases op with
      | gates c w => exact (ne p).elim
      | save j src =>
        cases src with
        | measure i => exact Fin.elim0 i
        | nand a b ha hb =>
          change Function.update h j false = history A at p
          have bad : h j ≠ !(history A a && history A b) := by
            intro e
            apply ne
            rw [advanceBits,← e,← p,Function.update_idem,Function.update_eq_self]
          rw [Op.kraus,Source.effect,p,ite_eq_right bad,Matrix.zero_mul]
    · rw [ih _ p,Matrix.mul_zero]

theorem old_path (A : Program 0 s) (ok : Valid A) (h : Bits s) :
    path A h = if h = history A then 1 else 0 := by
  split
  · rename_i same
    subst h
    have comp := CircuitDefer.complete A ok
    rw [Finset.sum_eq_single_of_mem (history A) (Finset.mem_univ _)] at comp
    · rcases path_values A (history A) with e | e
      · rw [e,Matrix.mul_zero] at comp
        exact (zero_ne_one comp).elim
      · exact e
    · intro h _ ne
      rw [path_outside A h ne, Matrix.mul_zero]
  · exact path_outside A h ‹_›

theorem extend_one (d r : ℕ) : extendReference d r 1 = 1 := Matrix.one_kronecker_one

section Old
variable (A : Program 0 s) (ok : Valid A) (t : Bits s → Report)
local notation "old" => CircuitDefer.action A ok t

theorem old_branch {r : ℕ} (i : Fin (2^s)) (ρ : JointOperator 1 r) :
    (old).instrument.branch i ρ = if i = basis s (history A) then ρ else 0 := by
  simp only [CircuitDefer.action,Instrument.branch,Finset.univ_unique,Finset.sum_singleton,
    old_path A ok,Equiv.symm_apply_eq]
  split
  · rw [extend_one,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  · rw [map_zero,Matrix.zero_mul,Matrix.zero_mul]

theorem old_selected {r : ℕ} (test : Report → Bool) (ρ : JointOperator 1 r) :
    selected (old) test ρ = if test (t (history A)) then ρ else 0 := by
  let j : Fin (old).outcomes := basis s (history A)
  rw [selected,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [old_branch A ok t j ρ,ite_eq_left rfl]
    simp only [CircuitDefer.action,j,Equiv.symm_apply_apply]
  · intro i _ ne
    rw [old_branch A ok t i ρ,ite_eq_right ne,ite_self]

theorem old_outcome (ρ : State 1) :
    (old).outcomeLaw ρ = PMF.pure (basis s (history A)) := by
  ext i
  have out : (old).branch ρ i = if i = basis s (history A) then ρ.density else 0 := by
    simp only [CircuitDefer.action,Action.branch,Finset.univ_unique,Finset.sum_singleton,
      old_path A ok,Equiv.symm_apply_eq]
    split <;> simp
  rw [Action.outcomeLaw,PMF.ofFintype_apply,Action.weight,out,PMF.pure_apply]
  split <;> simp [ρ.normalized]

theorem old_report (ρ : State 1) :
    ((old).outcomeLaw ρ).map (old).report = PMF.pure (t (history A)) := by
  rw [old_outcome,PMF.pure_map]
  simp only [CircuitDefer.action,Equiv.symm_apply_apply]

end Old
end
end OwfCommit.FreshAncilla.Coin
