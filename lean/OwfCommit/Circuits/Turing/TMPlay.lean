import OwfCommit.Circuits.Turing.TMCode

/-! The labelled execution retains the exact clock, including exhaustion.
It is used below to group the physical instructions into tape moves. -/
namespace OwfCommit.CircuitTM.Lower

open UniformWordMachine StackProgramCode StackProgramLower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (G : Generator)

def play : ℕ → Option (PC G) → Bank Stack → Option Word
  | 0, _, _ => none
  | _+1, none, _ => some []
  | k+1, some i, σ =>
    let ans := (micro G i).act σ
    (play k ans.1 ans.2.1).map (ans.2.2 ++ ·)

def atPC (j : Option (PC G)) (σ : Bank Stack) : Config (program G) :=
  state (block G) (Equiv.refl (Fin 3)) (labels G) j σ

theorem steps (k : ℕ) (j : Option (PC G)) (σ : Bank Stack) :
    ((program G).eval k (atPC G j σ)).map Result.output = play G k j σ := by
  induction k generalizing j σ with
  | zero => rfl
  | succ k ih =>
    cases j with
    | none =>
      have stop : (program G).step (atPC G none σ) = .halt := by
        unfold Program.step atPC state program
        simp only [command_at,command]
      rw [Program.eval,stop]
      rfl
    | some i =>
      let a := (micro G i).act σ
      have advanced : (program G).step (atPC G (some i) σ) =
          .advance (atPC G a.1 a.2.1) a.2.2.head? :=
        StackProgramLower.step (block G) (Equiv.refl (Fin 3)) (labels G) i σ
      rw [Program.eval,advanced]
      change (((program G).eval k (atPC G a.1 a.2.1)).map
        (Result.prepend a.2.2.head?)).map Result.output =
        (play G k a.1 a.2.1).map (a.2.2 ++ ·)
      rw [← ih]
      cases (program G).eval k (atPC G a.1 a.2.1) with
      | none => rfl
      | some out =>
        exact congrArg some (congrArg Result.output (head_word (micro G i) σ out.output out.steps))

theorem persists {k m : ℕ} {j : Option (PC G)} {σ : Bank Stack} {v : Word}
    (done : play G k j σ = some v) (more : k ≤ m) : play G m j σ = some v := by
  rw [← steps] at done ⊢
  obtain ⟨out,run,rfl⟩ := Option.map_eq_some_iff.mp done
  rw [Program.eval_more_fuel _ _ _ _ run more]
  rfl

def bank (w l r : Word) : Bank Stack := fun i =>
  if i = 0 then w else if i = 1 then l else r

theorem starts (k : ℕ) (w : Word) :
    ((program G).run k w).map Result.output = play G k (some (entry G 0)) (bank w [] []) := by
  have eq : (program G).start w = atPC G (some (entry G 0)) (bank w [] []) := by
    have h : init (0 : Stack) w = bank w [] [] := by
      funext i
      simp [init,bank]
    rw [← h]
    exact start_state (block G) (Equiv.refl (Fin 3)) (labels G) 0 w rfl (start_label G)
  rw [Program.run,eq,steps]

@[simp] theorem bank_zero (w l r : Word) : bank w l r 0 = w := rfl
@[simp] theorem bank_one (w l r : Word) : bank w l r 1 = l := rfl
@[simp] theorem bank_two (w l r : Word) : bank w l r 2 = r := rfl

@[simp] theorem bank_set_zero (w l r x : Word) :
    Function.update (bank w l r) 0 x = bank x l r := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem bank_set_one (w l r x : Word) :
    Function.update (bank w l r) 1 x = bank w x r := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem bank_set_two (w l r x : Word) :
    Function.update (bank w l r) 2 x = bank w l x := by
  funext i
  fin_cases i <;> rfl

end OwfCommit.CircuitTM.Lower
