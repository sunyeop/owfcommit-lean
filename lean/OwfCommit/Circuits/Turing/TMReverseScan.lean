import OwfCommit.Circuits.Turing.TMReverseMemory

/-! Serializing the parallel head reads and writes. The order is
arbitrary but fixed, with every tape visited once in each traversal. -/
namespace OwfCommit.CircuitTMReverse.Back

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {T Q : Type} [DecidableEq T] {n : ℕ}

def depth : List T → ℕ
  | [] => 0
  | _::is => depth is + 4

omit [DecidableEq T] in
theorem depth_eq (is : List T) : depth is = 4*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [depth,ih,List.length_cons,Nat.mul_succ]

def scan (is : List T) (v : T → Pair) (k : (T → Pair) → Plan (Slots T) Q n) :
    Plan (Slots T) Q (n + depth is) :=
  match is with
  | [] => k v
  | i::js => fetch i fun a => scan js (Function.update v i a) k

def store (is : List T) (v : T → Pair) (s : T → Symbol) (m : T → Motion)
    (p : Plan (Slots T) Q n) : Plan (Slots T) Q (n + depth is) :=
  match is with
  | [] => p
  | i::js => restore i (v i).1 (s i) (m i) (store js v s m p)

theorem scan_play {is : List T} (h : is.Nodup) (d : T → Cells) (v : T → Pair)
    (k : (T → Pair) → Plan (Slots T) Q n) :
    play (scan is v k) (mem d) =
      play (k fun i => if i ∈ is then (d i).seen else v i)
        (mem fun i => if i ∈ is then (d i).rest else d i) := by
  induction is generalizing d v with
  | nil => simp [scan]
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rw [scan,fetch_play,ih nd]
    congr 2 <;> funext j <;> by_cases eq : j = i <;> simp [eq,fresh]

theorem store_play {is : List T} (h : is.Nodup) (d : T → Cells) (v : T → Pair)
    (s : T → Symbol) (m : T → Motion) (p : Plan (Slots T) Q n) :
    play (store is v s m p) (mem d) = play p
      (mem fun i => if i ∈ is then (d i).fill (v i).1 (s i) (m i) else d i) := by
  induction is generalizing d with
  | nil => simp [store]
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rw [store,restore_play,ih nd]
    congr 2
    funext j
    by_cases eq : j = i <;> simp [eq,fresh]

/-- A traversal is selected once at compile time. Both the list and
the resulting state space depend only on the fixed set of tapes. -/
structure Traversal (T : Type) where
  order : List T
  unique : order.Nodup
  full : ∀ i, i ∈ order

theorem exists_traversal (T : Type) [Fintype T] : Nonempty (Traversal T) :=
  ⟨⟨Finset.univ.toList,Finset.nodup_toList _,fun _ => by simp⟩⟩

variable (t : Traversal T)

def rest (d : T → Cells) := fun i => (d i).rest
def seen (d : T → Cells) := fun i => (d i).seen
def changed (d : T → Cells) (s : T → Symbol) (m : T → Motion) :=
  fun i => (d i).after (s i) (m i)

theorem scan_all (d : T → Cells) (k : (T → Pair) → Plan (Slots T) Q n) :
    play (scan t.order (fun _ => (none,none)) k) (mem d) = play (k (seen d)) (mem (rest d)) := by
  rw [scan_play t.unique]
  simp only [t.full,ite_true]
  rfl

theorem store_all (d : T → Cells) (s : T → Symbol) (m : T → Motion) (p : Plan (Slots T) Q n) :
    play (store t.order (seen d) s m p) (mem (rest d)) = play p (mem (changed d s m)) := by
  rw [store_play t.unique]
  simp only [t.full,ite_true,seen,rest]
  rfl

end OwfCommit.CircuitTMReverse.Back
