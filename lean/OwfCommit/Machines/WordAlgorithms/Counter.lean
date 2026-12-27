import OwfCommit.OneWayness.FairTapeMachine

/-! Tick a finite counter table, freezing the first completed result and returning zero on timeout. -/
namespace OwfCommit.WordAlgorithmCounter

open FairTapeMachine (CounterProgram)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : CounterProgram)

abbrev Label := Fin (P.labels+1)
abbrev Reg := Fin (P.registers+1)

structure State where
  pc : Option (Label P)
  regs : Reg P → ℕ
  out : ℕ

def active (i : Label P) (v : Reg P → ℕ) : State P := ⟨some i,v,0⟩

def start (n : ℕ) : State P := active P 0 (fun i => if i = 0 then n else 0)

def op : Option (Label P) → State P → State P
  | none, q => q
  | some i, q =>
    match P.table i with
    | .halt j => ⟨none,q.regs,q.regs j⟩
    | .inc j l => active P l (Function.update q.regs j (q.regs j + 1))
    | .dec j z l =>
      if q.regs j = 0 then active P z q.regs
      else active P l (Function.update q.regs j (q.regs j - 1))

def step (q : State P) := op P q.pc q
def steps (k : ℕ) (q : State P) := (step P)^[k] q
def atTime (n k : ℕ) := steps P k (start P n)

theorem halted (k : ℕ) (v : Reg P → ℕ) (a : ℕ) : steps P k ⟨none,v,a⟩ = ⟨none,v,a⟩ := by
  apply Function.iterate_fixed
  rfl

theorem advance (k : ℕ) (q : State P) :
    steps P (k+1) q = step P (steps P k q) := Function.iterate_succ_apply' ..

theorem result (k : ℕ) (i : Label P) (v : Reg P → ℕ) :
    (steps P k (active P i v)).out = ((P.eval k i v).getD (0,k)).1 := by
  induction k generalizing i v with
  | zero => rfl
  | succ k ih =>
    rw [show steps P (k+1) (active P i v) = steps P k (step P (active P i v))
      from Function.iterate_succ_apply ..,CounterProgram.eval]
    have go (j : Label P) (r : Reg P → ℕ) :
        (steps P k (active P j r)).out =
        (((P.eval k j r).map (fun (x,t) => (x,t+1))).getD (0,k+1)).1 := by
      rw [ih]
      cases P.eval k j r <;> rfl
    simp only [step,active,op]
    cases e : P.table i with
    | halt j => simp only [halted]; rfl
    | inc j l => exact go l _
    | dec j z l => dsimp only; split <;> exact go _ _

def Small (q : State P) (b : ℕ) := (∀ i, q.regs i ≤ b) ∧ q.out ≤ b

theorem op_small {q : State P} {b : ℕ} (h : Small P q b) (a : Option (Label P)) :
    Small P (op P a q) (b+1) := by
  obtain ⟨r,o⟩ := h
  have same (i : Option (Label P)) (v : ℕ) (le : v ≤ b) :
      Small P ⟨i,q.regs,v⟩ (b+1) :=
    ⟨fun j => Nat.le_succ_of_le (r j),Nat.le_succ_of_le le⟩
  have changed (i : Label P) (j : Reg P) (v : ℕ) (le : v ≤ b+1) :
      Small P (active P i (Function.update q.regs j v)) (b+1) := by
    refine ⟨fun l => ?_,Nat.zero_le _⟩
    simp only [active,Function.update_apply]
    split
    · exact le
    · exact Nat.le_succ_of_le (r _)
  cases a with
  | none => exact same _ _ o
  | some i =>
    rw [op]
    cases P.table i with
    | halt j => exact same _ _ (r j)
    | inc j l => exact changed _ _ _ (Nat.succ_le_succ (r j))
    | dec j z l =>
      dsimp only
      split
      · exact same _ 0 (Nat.zero_le _)
      · exact changed _ _ _ ((Nat.sub_le ..).trans (Nat.le_succ_of_le (r j)))

theorem small (n i : ℕ) : Small P (atTime P n i) (n+i) := by
  induction i with
  | zero =>
    refine ⟨fun j => ?_,Nat.zero_le _⟩
    change (if j = 0 then n else 0) ≤ n
    split <;> omega
  | succ i ih =>
    unfold atTime
    rw [advance]
    exact op_small P ih _

end OwfCommit.WordAlgorithmCounter
