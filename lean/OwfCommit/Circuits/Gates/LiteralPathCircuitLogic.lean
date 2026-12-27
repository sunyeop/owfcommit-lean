import OwfCommit.Machines.ReversibleTransducerLogic

/-! Literal Boolean operations for addressed path circuit layers. -/
namespace OwfCommit.LiteralPathCircuitLogic

open TwoPhaseCommitment ReversibleTransducerLogic

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {m : ℕ}

/-- A conjunction on distinct addressed inputs. -/
def testOfLiterals (xs : List (Fin m × Bool)) (h : (xs.map Prod.fst).Nodup) : List (Test m) :=
  [⟨xs,h⟩]

@[simp] theorem testOfLiterals_eval (xs : List (Fin m × Bool)) (h : (xs.map Prod.fst).Nodup) (x : Bits m) :
    eval (testOfLiterals xs h) x = xs.all (fun (i,b) => x i == b) := by
  simp [testOfLiterals,eval,Test.eval]

theorem testOfLiterals_count (xs : List (Fin m × Bool)) (h : (xs.map Prod.fst).Nodup) :
    (testOfLiterals xs h).length ≤ 1 := Nat.le_refl 1

theorem testOfLiterals_arity (xs : List (Fin m × Bool)) (h : (xs.map Prod.fst).Nodup)
    (t : Test m) (ht : t ∈ testOfLiterals xs h) : t.literals.length ≤ m := by
  simp only [testOfLiterals,List.mem_singleton] at ht
  subst t
  simpa only [List.length_map,Fintype.card_fin] using h.length_le_card

def clear (m : ℕ) : List (Test m) := []

def on (m : ℕ) : List (Test m) := testOfLiterals [] (by simp)

def copy (i : Fin m) : List (Test m) := testOfLiterals [(i,true)] (by simp)

@[simp] theorem clear_eval (x : Bits m) : eval (clear m) x = false := rfl

@[simp] theorem on_eval (x : Bits m) : eval (on m) x = true := rfl

@[simp] theorem copy_eval (i : Fin m) (x : Bits m) : eval (copy i) x = x i := by
  simp [copy]

def joinTests (a b : Test m) (apart : List.Disjoint (a.literals.map Prod.fst) (b.literals.map Prod.fst)) : Test m :=
  ⟨a.literals ++ b.literals, by
    rw [List.map_append,List.nodup_append]
    refine ⟨a.nodup,b.nodup,?_⟩
    intro i hi j hj same
    exact List.disjoint_left.mp apart hi (same ▸ hj)⟩

@[simp] theorem joinTests_eval (a b : Test m)
    (apart : List.Disjoint (a.literals.map Prod.fst) (b.literals.map Prod.fst)) (x : Bits m) :
    (joinTests a b apart).eval x = (a.eval x && b.eval x) := by
  simp [joinTests,Test.eval,List.all_append]

/-- A conjunction of the requested values. Repeated mentions have one control. -/
def matchTest (xs : List (Fin m)) (pattern : Bits m) : Test m :=
  ⟨xs.dedup.map (fun i => (i,pattern i)), by
    rw [List.map_map]
    change (xs.dedup.map id).Nodup
    simpa using List.nodup_dedup xs⟩

theorem matchTest_eval (xs : List (Fin m)) (pattern x : Bits m) :
    (matchTest xs pattern).eval x = xs.all (fun i => x i == pattern i) := by
  simp only [matchTest,Test.eval,List.all_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_dedup,Function.comp_apply]

theorem matchTest_arity (xs : List (Fin m)) (pattern : Bits m) :
    (matchTest xs pattern).literals.length ≤ xs.length := by
  simpa only [matchTest,List.length_map] using (List.dedup_sublist xs).length_le

theorem matchTest_arity_width (xs : List (Fin m)) (pattern : Bits m) :
    (matchTest xs pattern).literals.length ≤ m := by
  simpa only [matchTest,List.length_map,Fintype.card_fin] using (List.nodup_dedup xs).length_le_card

/-- XOR the constant one with the conjunction that all nominated bits are zero. -/
def anyTest : List (Fin m) → List (Test m)
  | [] => clear m
  | i::xs => on m ++ [matchTest (i::xs) (fun _ => false)]

@[simp] theorem anyTest_eval (xs : List (Fin m)) (x : Bits m) :
    eval (anyTest xs) x = xs.any x := by
  cases xs with
  | nil => rfl
  | cons i xs =>
    change xor true (xor ((matchTest (i::xs) (fun _ => false)).eval x) false) = (i::xs).any x
    rw [Bool.xor_false,Bool.true_xor,matchTest_eval,List.any_eq_not_all_not]
    have eq : (fun j => x j == false) = fun j => !x j := by
      funext j
      cases x j <;> rfl
    rw [eq]

theorem anyTest_count (xs : List (Fin m)) : (anyTest xs).length ≤ 2 := by
  cases xs <;> simp [anyTest,clear,on,testOfLiterals]

theorem anyTest_arity (xs : List (Fin m)) (t : Test m) (ht : t ∈ anyTest xs) :
    t.literals.length ≤ xs.length := by
  cases xs with
  | nil => simp [anyTest,clear] at ht
  | cons i xs =>
    simp only [anyTest,on,testOfLiterals,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact Nat.zero_le _
    · exact matchTest_arity _ _

theorem anyTest_arity_width (xs : List (Fin m)) (t : Test m) (ht : t ∈ anyTest xs) :
    t.literals.length ≤ m := by
  cases xs with
  | nil => simp [anyTest,clear] at ht
  | cons i xs =>
    simp only [anyTest,on,testOfLiterals,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact Nat.zero_le _
    · exact matchTest_arity_width _ _

/-- A literal table indexed by a list of distinct locations in the input. -/
def conjunctionOfFn (n : ℕ) (location : Fin n ↪ Fin m) (pattern : Bits n) : List (Test m) :=
  testOfLiterals ((List.finRange n).map (fun i => (location i,pattern i))) (by
    simpa only [List.map_map,Function.comp_def] using (List.nodup_finRange n).map location.injective)

theorem conjunctionOfFn_eval (n : ℕ) (location : Fin n ↪ Fin m) (pattern : Bits n) (x : Bits m) :
    eval (conjunctionOfFn n location pattern) x = (List.finRange n).all (fun i => x (location i) == pattern i) := by
  rw [conjunctionOfFn,testOfLiterals_eval,List.all_map]
  rfl

end OwfCommit.LiteralPathCircuitLogic
