import OwfCommit.Circuits.Gates.OpcodeBoundaries
import OwfCommit.Machines.ReversibleTransducerLogic

/-! The boundary transition is a small Boolean table on a one-hot state
and the next input bit. Each term tests only the active state and that bit. -/
namespace OwfCommit.OpcodeBoundariesTable

open ClassicalInteraction OpcodeBoundaries
open ReversibleTransducerLogic (Test eval)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

def encode : State → Fin 16
  | .marker => 0
  | .first => 1
  | .second false => 2
  | .second true => 3
  | .third false false => 4
  | .third false true => 5
  | .third true false => 6
  | .third true true => 7
  | .inverse .one => 8
  | .inverse .two => 9
  | .inverse .three => 10
  | .operand .one => 11
  | .operand .two => 12
  | .operand .three => 13
  | .closed => 14
  | .invalid => 15

def decode (i : Fin 16) : State :=
  match i.val with
  | 0 => .marker
  | 1 => .first
  | 2 => .second false
  | 3 => .second true
  | 4 => .third false false
  | 5 => .third false true
  | 6 => .third true false
  | 7 => .third true true
  | 8 => .inverse .one
  | 9 => .inverse .two
  | 10 => .inverse .three
  | 11 => .operand .one
  | 12 => .operand .two
  | 13 => .operand .three
  | 14 => .closed
  | _ => .invalid

@[simp] theorem decode_encode (s : State) : decode (encode s) = s := by
  cases s with
  | marker | first | closed | invalid => rfl
  | second a => cases a <;> rfl
  | third a b => cases a <;> cases b <;> rfl
  | inverse c | operand c => cases c <;> rfl

def oneHot (s : State) : Bits 16 := fun i => decide (i = encode s)

def input (s : State) (b : Bool) : Bits 17 := Fin.append (oneHot s) (fun _ : Fin 1 => b)

def output (s : State) (b : Bool) : Bits 17 := input (step s b) (emit s b).1

@[simp] theorem input_left (s : State) (b : Bool) (i : Fin 16) : input s b i.castSucc = oneHot s i :=
  Fin.append_left (oneHot s) (fun _ : Fin 1 => b) i

@[simp] theorem input_right (s : State) (b : Bool) : input s b (Fin.last 16) = b :=
  Fin.append_right (oneHot s) (fun _ : Fin 1 => b) 0

private def term (p : Fin 16 × Bool) : Test 17 :=
  ⟨[(p.1.castSucc,true),(Fin.last 16,p.2)],by
    have different : p.1.castSucc ≠ (16 : Fin 17) := by
      intro eq
      exact (Nat.ne_of_lt p.1.isLt) (congrArg (fun i : Fin 17 => i.val) eq)
    simp [different]⟩

private theorem term_truth (s : State) (b : Bool) (p : Fin 16 × Bool) :
    (term p).eval (input s b) = decide (p = (encode s,b)) := by
  obtain ⟨i,c⟩ := p
  have left : input s b i.castSucc = decide (i = encode s) :=
    Fin.append_left (oneHot s) (fun _ : Fin 1 => b) i
  have right : input s b (Fin.last 16) = b :=
    Fin.append_right (oneHot s) (fun _ : Fin 1 => b) 0
  simp only [term,Test.eval,List.all_cons,List.all_nil,Bool.and_true,left,right]
  cases b <;> cases c <;> simp

private def domain : List (Fin 16 × Bool) := (List.finRange 16).product [false,true]

def tests (j : Fin 17) : List (Test 17) :=
  (domain.filter (fun p => output (decode p.1) p.2 j)).map term

private theorem eval_one (s : State) (b : Bool) (xs : List (Fin 16 × Bool)) (different : xs.Nodup) :
    eval (xs.map term) (input s b) = decide ((encode s,b) ∈ xs) := by
  induction xs with
  | nil => simp [eval]
  | cons y ys ih =>
    have fresh := (List.nodup_cons.mp different).1
    simp only [List.map_cons,eval,term_truth,ih (List.nodup_cons.mp different).2,List.mem_cons]
    by_cases h : y = (encode s,b)
    · subst y
      simp [fresh]
    · simp [h,Ne.symm h]

theorem truth (s : State) (b : Bool) (j : Fin 17) : eval (tests j) (input s b) = output s b j := by
  have nodup : domain.Nodup :=
    List.Nodup.product (List.nodup_finRange 16) (by decide : ([false,true] : List Bool).Nodup)
  unfold tests
  rw [eval_one s b _ (nodup.filter _)]
  simp [domain,decode_encode]

theorem literals_bound (j : Fin 17) (u : Test 17) (mem : u ∈ tests j) : u.literals.length ≤ 2 := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact le_rfl

theorem tests_bound (j : Fin 17) : (tests j).length ≤ 32 := by
  rw [tests,List.length_map]
  calc
    _ ≤ domain.length := List.length_filter_le _ _
    _ = 32 := by decide

end OwfCommit.OpcodeBoundariesTable
