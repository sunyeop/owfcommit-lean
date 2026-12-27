import OwfCommit.Circuits.Turing.TMReversePlan

/-! Lowering a finite set of fixed-depth plans to one ordinary stack
program. The final transfer uses exactly one step for a jump or halt.
Thus timeout can be related at every whole number of plan executions. -/
namespace OwfCommit.CircuitTMReverse.Back

open StackProgramCode StackProgramLower
open UniformWordMachine (Program Result)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev PC (S Q : Type) (m : ℕ) := Q ⊕ ((i : Fin (m+1)) × Plan S Q (i.val+1))

variable {S Q : Type} {m : ℕ}

def point : {n : ℕ} → n ≤ m+1 → Plan S Q n → Option (PC S Q m)
  | 0, _, q => Option.map Sum.inl (show Option Q from q)
  | n+1, h, p => some (.inr ⟨⟨n,h⟩,p⟩)

variable (plans : Q → Plan S Q (m+1))

def pc (q : Q) : PC S Q m := .inr ⟨⟨m,Nat.lt_succ_self m⟩,plans q⟩

def instr : PC S Q m → Op S (Option (PC S Q m))
  | .inl q => .go (some (pc plans q))
  | .inr ⟨i,p⟩ =>
    (show Op S (Plan S Q i.val) from p).map (point i.isLt.le)

variable [DecidableEq S]

def execute : ℕ → Option (PC S Q m) → Bank S → Option Word
  | 0, _, _ => none
  | _+1, none, _ => some []
  | k+1, some i, σ =>
    let z := (instr plans i).act σ
    (execute k z.1 z.2.1).map (z.2.2 ++ ·)

def resume (k : ℕ) : Option Q → Bank S → Option Word
  | none, _ => some []
  | some q, σ => execute plans k (some (pc plans q)) σ

theorem execute_plan (k : ℕ) {n : ℕ} (fit : n ≤ m+1) (p : Plan S Q n) (σ : Bank S) :
    execute plans (k+n+1) (point fit p) σ =
      let z := play p σ
      (resume plans k z.1 z.2.1).map (z.2.2 ++ ·) := by
  induction n generalizing σ with
  | zero =>
    change Option Q at p
    cases p with
    | none => rfl
    | some q => rfl
  | succ n ih =>
    change Op S (Plan S Q n) at p
    rw [point,execute,instr,Op.mapped,play]
    let a := p.act σ
    change (execute plans (k+n+1) (point (by omega) a.1) a.2.1).map (a.2.2 ++ ·) = _
    rw [ih]
    dsimp only [a]
    simp only [Option.map_map,Function.comp_def,List.append_assoc]

theorem execute_cycle (k : ℕ) (q : Q) (σ τ : Bank S) (next : Option Q) (bits : Word)
    (run : play (plans q) σ = (next,τ,bits)) :
    execute plans (k+(m+2)) (some (pc plans q)) σ =
      (resume plans k next τ).map (bits ++ ·) := by
  have h := execute_plan plans k le_rfl (plans q) σ
  rw [run] at h
  exact h

variable [Finite S] [Finite Q] (q : Q)

def controller : Block S := ⟨PC S Q m,inferInstance,pc plans q,instr plans⟩

theorem physical (src : S) : ∃ P : Program, ∀ k w,
    (P.run k w).map Result.output = execute plans k (some (pc plans q)) (init src w) := by
  let B := controller plans q
  obtain ⟨s,r,rs⟩ := numbering src
  obtain ⟨l,p,ps⟩ := numbering (some B.entry)
  let P := compiled B r p
  have eq (k : ℕ) (j : Option (PC S Q m)) (σ : Bank S) :
      (P.eval k (state B r p j σ)).map Result.output = execute plans k j σ := by
    induction k generalizing j σ with
    | zero => rfl
    | succ k ih =>
      cases j with
      | none =>
        have stop : P.step (state B r p none σ) = .halt := by
          unfold P Program.step state
          simp only [command_at,command]
        rw [Program.eval,stop]
        rfl
      | some i =>
        let a := (instr plans i).act σ
        have move : P.step (state B r p (some i) σ) =
            .advance (state B r p a.1 a.2.1) a.2.2.head? := step B r p i σ
        rw [Program.eval,move,execute]
        change ((P.eval k (state B r p a.1 a.2.1)).map
          (Result.prepend a.2.2.head?)).map Result.output =
          (execute plans k a.1 a.2.1).map (a.2.2 ++ ·)
        rw [← ih]
        cases P.eval k (state B r p a.1 a.2.1) with
        | none => rfl
        | some out =>
          exact congrArg some (congrArg Result.output
            (head_word (instr plans i) σ out.output out.steps))
  refine ⟨P,fun k w => ?_⟩
  rw [Program.run,start_state B r p src w rs ps]
  exact eq k (some (pc plans q)) (init src w)

end OwfCommit.CircuitTMReverse.Back
