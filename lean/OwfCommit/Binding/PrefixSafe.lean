import OwfCommit.Machines.UniformWordMachine

/-! Dynamic certification of input padding for the uniform word machine.
Stack zero starts with the supplied word. A pop from the empty input stack
is the only instruction that can observe a new suffix for the first time. -/
namespace OwfCommit.PrefixSafe

open UniformWordMachine

variable {P : Program}

private def allowed (x : Config P) : Bool :=
  match P.table[x.label.val]'x.label.isLt with
  | .pop i _ _ _ => !(i.val == 0 && (x.cells[i.val]'i.isLt).isEmpty)
  | _ => true

private def check : ℕ → Config P → Bool
  | 0, _ => true
  | fuel+1, x => allowed x &&
      match P.step x with
      | .halt => true
      | .advance y _ => check fuel y

/-- Check only the transitions executed within the machine's actual clock.
Other stacks may be empty. A pop of the last available input bit is safe. -/
def safe (M : Machine) (n : ℕ) (word : List Bool) : Bool :=
  check (M.fuel n) (M.program.start word)

private def extend {k : ℕ} (spare : List Bool) (v : Vector (List Bool) k) :
    Vector (List Bool) k :=
  Vector.ofFn fun i => (v[i.val]'i.isLt) ++ if i.val = 0 then spare else []

private theorem extend_get {k : ℕ} (spare : List Bool) (v : Vector (List Bool) k)
    (i : Fin k) :
    (extend spare v)[i.val]'i.isLt = (v[i.val]'i.isLt) ++ if i.val = 0 then spare else [] := by
  simp [extend]

private theorem extend_set {k : ℕ} (spare : List Bool) (v : Vector (List Bool) k)
    (i : Fin k) (word : List Bool) :
    extend spare (v.set i.val word i.isLt) =
      (extend spare v).set i.val (word ++ if i.val = 0 then spare else []) i.isLt := by
  apply Vector.ext
  intro j hj
  by_cases eq : i.val = j
  · subst j
    simp [extend]
  · simp [extend, Vector.getElem_set, eq]

private def pad (spare : List Bool) (x : Config P) : Config P :=
  { x with cells := extend spare x.cells }

private def padStep (spare : List Bool) : Transition P → Transition P
  | .halt => .halt
  | .advance x b => .advance (pad spare x) b

private theorem step_pad (spare : List Bool) (x : Config P) (ok : allowed x = true) :
    P.step (pad spare x) = padStep spare (P.step x) := by
  unfold allowed at ok
  unfold Program.step
  cases ins : P.table[x.label.val]'x.label.isLt with
  | halt | jump | emit => simp only [pad, ins, padStep]
  | push i b l =>
    simp only [pad, ins, padStep, extend_get, extend_set, List.cons_append]
  | pop i e z o =>
    cases cell : x.cells[i.val]'i.isLt with
    | nil =>
      have ne : i.val ≠ 0 := by
        intro h
        simp only [ins, cell] at ok
        simp [h] at ok
      simp only [pad, ins, padStep, extend_get, cell, ite_eq_right ne, List.append_nil]
    | cons b rest =>
      simp only [pad, ins, padStep, extend_get, cell, List.cons_append, extend_set]

private theorem eval_pad (fuel : ℕ) (spare : List Bool) (x : Config P)
    (ok : check fuel x = true) : P.eval fuel (pad spare x) = P.eval fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    rw [check, Bool.and_eq_true] at ok
    rw [Program.eval, Program.eval, step_pad spare x ok.1]
    cases step : P.step x with
    | halt => rfl
    | advance y b =>
      have tail : check fuel y = true := by simpa only [step] using ok.2
      simp only [padStep, ih y tail]

/-- Adding arbitrary trailing bits preserves the entire result, including
the number of executed instructions and the possibility of running out of fuel. -/
theorem run_append (M : Machine) (n : ℕ) (word spare : List Bool)
    (h : safe M n word = true) : M.run n (word ++ spare) = M.run n word := by
  have start : M.program.start (word ++ spare) = pad spare (M.program.start word) := by
    simp only [Program.start, pad, extend]
    congr 1
    apply Vector.ext
    intro i hi
    by_cases z : i = 0
    · subst i
      simp
    · simp [show (⟨i,hi⟩ : Fin (M.program.extraStacks+1)) ≠ 0 from
        fun he => z (congrArg Fin.val he)]
  unfold Machine.run Program.run
  rw [start]
  exact eval_pad _ _ _ h

end OwfCommit.PrefixSafe
