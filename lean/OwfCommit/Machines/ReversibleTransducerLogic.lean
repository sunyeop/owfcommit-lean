import OwfCommit.Opening.OpeningNativeExchange
import OwfCommit.Opening.OpeningControlledGate

/-! Compile Boolean XOR-of-minterms into addressed reversible toggles. -/
namespace OwfCommit.ReversibleTransducerLogic

open ClassicalInteraction Matrix SimulatorCost TwoPhaseCommitment FiniteGateSet
open OpeningControlledGate (Word)
open scoped BigOperators

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream

structure Test (m : ℕ) where
  literals : List (Fin m × Bool)
  nodup : (literals.map Prod.fst).Nodup

def Test.eval {m : ℕ} (t : Test m) (x : Bits m) : Bool :=
  t.literals.all (fun literal => x literal.1 == literal.2)

def eval {m : ℕ} : List (Test m) → Bits m → Bool
  | [], _ => false
  | t::ts, x => xor (t.eval x) (eval ts x)

/-- The spare is disjoint from the logical registers and may contain any bit. -/
structure Layout (q m k : ℕ) where
  input : Fin m ↪ Fin q
  output : Fin k ↪ Fin q
  spare : Fin q
  input_ne_output : ∀ i j, input i ≠ output j
  input_ne_spare : ∀ i, input i ≠ spare
  output_ne_spare : ∀ j, output j ≠ spare

variable {q m k : ℕ}

def read (L : Layout q m k) (x : Bits q) : Bits m := fun i => x (L.input i)

private def controls (L : Layout q m k) (t : Test m) : List (Fin q) :=
  (t.literals.map Prod.fst).map L.input

private theorem distinct (L : Layout q m k) (j : Fin k) (t : Test m) :
    (L.output j :: L.spare :: controls L t).Nodup := by
  refine .cons ?_ (.cons ?_ (t.nodup.map L.input.injective))
  · intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · exact L.output_ne_spare j eq
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
      exact L.input_ne_output i j eq
  · intro mem
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    exact L.input_ne_spare i eq

private def literalAt (L : Layout q m k) : List (Fin m × Bool) → Bits q
  | [], _ => false
  | (i,b)::ls, a => if a = L.input i then b else literalAt L ls a

private theorem literalAt_of_mem (L : Layout q m k) (ls : List (Fin m × Bool))
    (nodup : (ls.map Prod.fst).Nodup) (i : Fin m) (b : Bool) (mem : (i,b) ∈ ls) :
    literalAt L ls (L.input i) = b := by
  induction ls with
  | nil => simp at mem
  | cons head rest ih =>
    obtain ⟨j,c⟩ := head
    rcases List.mem_cons.mp mem with same | tail
    · cases same
      simp [literalAt]
    · have fresh := (List.nodup_cons.mp nodup).1
      have ne : L.input i ≠ L.input j := by
        intro eq
        have same := L.input.injective eq
        subst j
        exact fresh (List.mem_map.mpr ⟨(i,b),tail,rfl⟩)
      simp only [literalAt,ite_eq_right ne]
      exact ih (List.nodup_cons.mp nodup).2 tail

private theorem selected_eq (L : Layout q m k) (t : Test m) (x : Bits q) :
    OpeningNativeExchange.selected (controls L t) (literalAt L t.literals) x = t.eval (read L x) := by
  simp only [OpeningNativeExchange.selected,controls,List.map_map,List.all_map,Test.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall_congr' fun literal => forall_congr' fun mem => ?_
  obtain ⟨i,b⟩ := literal
  change (x (L.input i) == literalAt L t.literals (L.input i)) = true ↔ (read L x i == b) = true
  rw [literalAt_of_mem L t.literals t.nodup i b mem]
  rfl

private def termWord (L : Layout q m k) (j : Fin k) (t : Test m) : Word q :=
  OpeningNativeExchange.word (controls L t) (literalAt L t.literals) (L.output j) L.spare (distinct L j t)

private def termApply (L : Layout q m k) (j : Fin k) (t : Test m) (x : Bits q) : Bits q :=
  Function.update x (L.output j) (xor (x (L.output j)) (t.eval (read L x)))

private def wordAt (L : Layout q m k) (j : Fin k) (ts : List (Test m)) : Word q :=
  ts.flatMap (termWord L j)

private def applyAt (L : Layout q m k) (j : Fin k) : List (Test m) → Bits q → Bits q
  | [], x => x
  | t::ts, x => applyAt L j ts (termApply L j t x)

private theorem applyAt_other (L : Layout q m k) (j : Fin k) (ts : List (Test m))
    (x : Bits q) (a : Fin q) (ne : a ≠ L.output j) : applyAt L j ts x a = x a := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => simp only [applyAt,ih,termApply,Function.update_of_ne ne]

private theorem applyAt_read (L : Layout q m k) (j : Fin k) (ts : List (Test m)) (x : Bits q) :
    read L (applyAt L j ts x) = read L x := by
  funext i
  exact applyAt_other L j ts x (L.input i) (L.input_ne_output i j)

private theorem applyAt_output (L : Layout q m k) (j : Fin k) (ts : List (Test m)) (x : Bits q) :
    applyAt L j ts x (L.output j) = xor (x (L.output j)) (eval ts (read L x)) := by
  induction ts generalizing x with
  | nil => simp [applyAt,eval]
  | cons t ts ih =>
    have same : read L (termApply L j t x) = read L x := applyAt_read L j [t] x
    rw [applyAt,ih,same]
    simp only [termApply,Function.update_self,eval,Bool.xor_assoc]

private def wordFrom (L : Layout q m k) (F : Fin k → List (Test m)) (js : List (Fin k)) : Word q :=
  js.flatMap (fun j => wordAt L j (F j))

private def applyFrom (L : Layout q m k) (F : Fin k → List (Test m)) : List (Fin k) → Bits q → Bits q
  | [], x => x
  | j::js, x => applyFrom L F js (applyAt L j (F j) x)

/-- Emit a literal gate word in target order. Each test restores its borrowed wire. -/
def word (L : Layout q m k) (F : Fin k → List (Test m)) : Word q := wordFrom L F (List.finRange k)

def raw (L : Layout q m k) (F : Fin k → List (Test m)) : List RawStep := (word L F).map GateStream.rawStep

@[simp] theorem decode_raw (L : Layout q m k) (F : Fin k → List (Test m)) :
    (raw L F).mapM (decodeStep q) = some (word L F) := OwfCommit.GateStream.validate_word_raw _

def apply (L : Layout q m k) (F : Fin k → List (Test m)) (x : Bits q) : Bits q :=
  applyFrom L F (List.finRange k) x

private theorem applyFrom_other (L : Layout q m k) (F : Fin k → List (Test m)) (js : List (Fin k))
    (x : Bits q) (a : Fin q) (ne : ∀ j ∈ js, a ≠ L.output j) : applyFrom L F js x a = x a := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [applyFrom,ih _ (fun i h => ne i (List.mem_cons_of_mem _ h)),applyAt_other]
    exact ne j (List.mem_cons_self ..)

private theorem applyFrom_output (L : Layout q m k) (F : Fin k → List (Test m)) (js : List (Fin k))
    (nodup : js.Nodup) (x : Bits q) (j : Fin k) :
    applyFrom L F js x (L.output j) =
      if j ∈ js then xor (x (L.output j)) (eval (F j) (read L x)) else x (L.output j) := by
  induction js generalizing x with
  | nil => simp [applyFrom]
  | cons i js ih =>
    rw [applyFrom,ih (List.nodup_cons.mp nodup).2]
    by_cases eq : j = i
    · subst j
      simp only [ite_eq_right (List.nodup_cons.mp nodup).1,List.mem_cons_self,ite_true,applyAt_output]
    · simp only [applyAt_other L i (F i) x (L.output j) (fun same => eq (L.output.injective same)),
        applyAt_read,List.mem_cons,eq,false_or]

/-- A dirty target is updated by XOR with its Boolean formula. -/
theorem apply_output (L : Layout q m k) (F : Fin k → List (Test m)) (x : Bits q) (j : Fin k) :
    apply L F x (L.output j) = xor (x (L.output j)) (eval (F j) (read L x)) := by
  simpa only [apply,List.mem_finRange,ite_true] using
    applyFrom_output L F (List.finRange k) (List.nodup_finRange k) x j

theorem apply_other (L : Layout q m k) (F : Fin k → List (Test m)) (x : Bits q)
    (a : Fin q) (ne : ∀ j, a ≠ L.output j) : apply L F x a = x a :=
  applyFrom_other L F (List.finRange k) x a (fun j _ => ne j)

@[simp] theorem apply_read (L : Layout q m k) (F : Fin k → List (Test m)) (x : Bits q) :
    read L (apply L F x) = read L x := by
  funext i
  exact apply_other L F x (L.input i) (L.input_ne_output i)

@[simp] theorem apply_spare (L : Layout q m k) (F : Fin k → List (Test m)) (x : Bits q) :
    apply L F x L.spare = x L.spare := apply_other L F x L.spare (fun j => (L.output_ne_spare j).symm)

private theorem termWord_length (L : Layout q m k) (j : Fin k) (t : Test m) :
    (termWord L j t).length ≤ 2*t.literals.length+(t.literals.length+1)^3 := by
  simpa only [termWord,controls,List.length_map] using
    OpeningNativeExchange.word_length (controls L t) (literalAt L t.literals) (L.output j) L.spare (distinct L j t)

private theorem wordAt_length (L : Layout q m k) (j : Fin k) (ts : List (Test m)) (arity : ℕ)
    (bounded : ∀ t ∈ ts, t.literals.length ≤ arity) :
    (wordAt L j ts).length ≤ (2*arity+(arity+1)^3) * ts.length := by
  induction ts with
  | nil => simp [wordAt]
  | cons t ts ih =>
    have ht := bounded t (List.mem_cons_self ..)
    have hpower : (t.literals.length+1)^3 ≤ (arity+1)^3 := Nat.pow_le_pow_left (by omega) _
    have term := termWord_length L j t
    have rest := ih (fun u hu => bounded u (List.mem_cons_of_mem _ hu))
    simp only [wordAt,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] at rest ⊢
    omega

/-- Linear gate count in the number of tests at any fixed arity bound. -/
theorem word_length (L : Layout q m k) (F : Fin k → List (Test m)) (arity : ℕ)
    (bounded : ∀ j t, t ∈ F j → t.literals.length ≤ arity) :
    (word L F).length ≤ (2*arity+(arity+1)^3) * ∑ j : Fin k, (F j).length := by
  have h (js : List (Fin k)) : (wordFrom L F js).length ≤
      (2*arity+(arity+1)^3) * (js.map (fun j => (F j).length)).sum := by
    induction js with
    | nil => simp [wordFrom]
    | cons j js ih =>
      simp only [wordFrom,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
      exact Nat.add_le_add (wordAt_length L j (F j) arity (bounded j)) ih
  simpa only [word,List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using h (List.finRange k)

theorem word_length_le_70 (L : Layout q m k) (F : Fin k → List (Test m))
    (bounded : ∀ j t, t ∈ F j → t.literals.length ≤ 3) :
    (word L F).length ≤ 70 * ∑ j : Fin k, (F j).length := word_length L F 3 bounded

noncomputable section
open scoped Classical

private theorem term_entry (L : Layout q m k) (j : Fin k) (t : Test m) (a b : Bits q) :
    run (termWord L j t) (basis q a) (basis q b) = if a = termApply L j t b then 1 else 0 := by
  rw [termWord,OpeningNativeExchange.entry,OpeningNativeExchange.move,selected_eq]
  rfl

private theorem empty_entry (a b : Bits q) :
    run ([] : Word q) (basis q a) (basis q b) = if a = b then 1 else 0 := by
  simp only [run,Matrix.one_apply,(basis q).injective.eq_iff]

private theorem append_entry {l₁ l₂ : Word q} {f g : Bits q → Bits q}
    (first : ∀ a b, run l₁ (basis q a) (basis q b) = if a = f b then 1 else 0)
    (second : ∀ a b, run l₂ (basis q a) (basis q b) = if a = g b then 1 else 0) (a b : Bits q) :
    run (l₁ ++ l₂) (basis q a) (basis q b) = if a = g (f b) then 1 else 0 := by
  rw [run_append,Matrix.mul_apply,Finset.sum_eq_single (basis q (f b))]
  · rw [first,second,ite_eq_left rfl,mul_one]
  · intro i _ ne
    obtain ⟨x,rfl⟩ := (basis q).surjective i
    rw [first,ite_eq_right (fun h => ne (congrArg (basis q) h)),mul_zero]
  · intro no
    exact (no (Finset.mem_univ _)).elim

private theorem wordAt_entry (L : Layout q m k) (j : Fin k) (ts : List (Test m)) (a b : Bits q) :
    run (wordAt L j ts) (basis q a) (basis q b) = if a = applyAt L j ts b then 1 else 0 := by
  induction ts generalizing a b with
  | nil => exact empty_entry a b
  | cons t ts ih => exact append_entry (term_entry L j t) ih a b

private theorem wordFrom_entry (L : Layout q m k) (F : Fin k → List (Test m)) (js : List (Fin k))
    (a b : Bits q) :
    run (wordFrom L F js) (basis q a) (basis q b) = if a = applyFrom L F js b then 1 else 0 := by
  induction js generalizing a b with
  | nil => exact empty_entry a b
  | cons j js ih => exact append_entry (wordAt_entry L j (F j)) ih a b

/-- The complete addressed gate word has the prescribed column at every basis input. -/
theorem entry (L : Layout q m k) (F : Fin k → List (Test m)) (a b : Bits q) :
    run (word L F) (basis q a) (basis q b) = if a = apply L F b then 1 else 0 :=
  wordFrom_entry L F (List.finRange k) a b

end
end OwfCommit.ReversibleTransducerLogic
