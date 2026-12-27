import OwfCommit.Machines.StackPrograms.Lower
import Mathlib.Data.Fintype.Pi

/-!
# Finite-depth instruction plans and their compilation

Branches consume exactly one elementary stack instruction. At the end
of a plan one instruction either jumps to the next plan or halts. The
bounded-depth plans form a finite set because each stack has a finite
address and each read has just three outcomes.
-/
namespace OwfCommit.CircuitTMReverse.Back

open StackProgramCode
open UniformWordMachine (Program Result)
set_option backward.isDefEq.respectTransparency false

def Plan (S Q : Type) : ℕ → Type
  | 0 => Option Q
  | n+1 => Op S (Plan S Q n)

variable {S Q L : Type}

private def instructions : L ⊕ (S × Bool × L) ⊕ (S × (Option Bool → L)) ⊕ (Bool × L) → Op S L
  | .inl q => .go q
  | .inr (.inl (i,b,q)) => .put i b q
  | .inr (.inr (.inl (i,k))) => .read i k
  | .inr (.inr (.inr (b,q))) => .out b q

theorem finite_op [Finite S] [Finite L] : Finite (Op S L) := by
  apply Finite.of_surjective instructions
  intro op
  cases op with
  | go q => exact ⟨.inl q,rfl⟩
  | put i b q => exact ⟨.inr (.inl (i,b,q)),rfl⟩
  | read i k => exact ⟨.inr (.inr (.inl (i,k))),rfl⟩
  | out b q => exact ⟨.inr (.inr (.inr (b,q))),rfl⟩

instance finite_plan [Finite S] [Finite Q] (n : ℕ) : Finite (Plan S Q n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite (Option Q))
  | succ n ih => exact finite_op (L := Plan S Q n)

variable {n m : ℕ}

def finish (q : Option Q) : Plan S Q 0 := q
def wait (p : Plan S Q n) : Plan S Q (n+1) := Op.go p
def emit (b : Option Bool) (p : Plan S Q n) : Plan S Q (n+1) :=
  match b with
  | some b => Op.out b p
  | none => Op.go p

def put (i : S) (b : Bool) (p : Plan S Q n) : Plan S Q (n+1) := Op.put i b p
def read (i : S) (k : Option Bool → Plan S Q n) : Plan S Q (n+1) := Op.read i k

variable [DecidableEq S]

def play : {n : ℕ} → Plan S Q n → Bank S → Option Q × Bank S × Word
  | 0, q, σ => (q,σ,[])
  | n+1, p, σ =>
    let a := (show Op S (Plan S Q n) from p).act σ
    let z := play a.1 a.2.1
    (z.1,z.2.1,a.2.2 ++ z.2.2)

@[simp] theorem play_finish (q : Option Q) (σ : Bank S) :
    play (finish q) σ = (q,σ,[]) := rfl

@[simp] theorem play_wait (p : Plan S Q n) (σ : Bank S) : play (wait p) σ = play p σ := rfl

theorem play_emit (b : Option Bool) (p : Plan S Q n) (σ : Bank S) :
    play (emit b p) σ = ((play p σ).1,(play p σ).2.1,b.toList ++ (play p σ).2.2) := by
  cases b <;> rfl

theorem play_put (i : S) (b : Bool) (p : Plan S Q n) (σ : Bank S) :
    play (put i b p) σ = play p (Function.update σ i (b::σ i)) := rfl

theorem play_read (i : S) (k : Option Bool → Plan S Q n) (σ : Bank S) :
    play (read i k) σ = play (k (σ i).head?) (Function.update σ i (σ i).tail) := by
  rw [play]
  change (let a := (Op.read i k).act σ
          let z := play a.1 a.2.1
          (z.1,z.2.1,a.2.2 ++ z.2.2)) = _
  rw [Op.act]
  cases h : σ i with
  | nil =>
    have same : Function.update σ i ([] : Word) = σ := by rw [← h,Function.update_eq_self]
    rw [List.tail_nil,same]
    rfl
  | cons => rfl

end OwfCommit.CircuitTMReverse.Back
