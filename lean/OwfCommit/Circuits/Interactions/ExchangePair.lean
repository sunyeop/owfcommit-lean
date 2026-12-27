import OwfCommit.Circuits.Interactions.ExchangeBase

/-! One controlled NOT acts on a full column with coefficient one.
Deriving the column formula before composing the three gates keeps
track of phases, including on arbitrary superpositions. -/
namespace OwfCommit.CircuitExchange

open VerifierInputWalk (Steps)
open FiniteGateSet (basis stepOf step_forward cnot_entry)
open SimulatorCost (run step)

variable {p : ℕ} (u v : Fin p)

def cx (x : Bits p) : Bits p := Function.update x v (xor (x v) (x u))

def exchange (x : Bits p) : Bits p := fun i =>
  if i = u then x v else if i = v then x u else x i

theorem cx_column (ne : u ≠ v) (x : Bits p) (i : Fin (2^p)) :
    step (stepOf (.cnot u v ne)) i (basis p x) =
      if i = basis p (cx u v x) then 1 else 0 := by
  obtain ⟨y,rfl⟩ := (basis p).surjective i
  simp only [step_forward,cnot_entry,(basis p).injective.eq_iff,cx]

theorem cx_then (ne : u ≠ v) (t : Steps p) (x : Bits p) (i : Fin (2^p)) :
    run (stepOf (.cnot u v ne) :: t) i (basis p x) = run t i (basis p (cx u v x)) := by
  rw [run,Matrix.mul_apply]
  simp [cx_column u v ne]

theorem three_cx (ne : u ≠ v) (x : Bits p) :
    cx u v (cx v u (cx u v x)) = exchange u v x := by
  funext i
  by_cases h : i = u
  · subst i
    cases a : x u <;> cases b : x v <;> simp [cx,exchange,ne,ne.symm,a,b]
  by_cases k : i = v
  · subst i
    cases a : x u <;> cases b : x v <;> simp [cx,exchange,ne,ne.symm,a,b]
  simp only [cx,Function.update_of_ne h,Function.update_of_ne k,exchange,
    ite_eq_right h,ite_eq_right k]

theorem triple_then (ne : u ≠ v) (t : Steps p) (x : Bits p) (i : Fin (2^p)) :
    run (triple u v ne ++ t) i (basis p x) = run t i (basis p (exchange u v x)) := by
  simp only [triple,List.cons_append,List.nil_append,cx_then,three_cx u v ne]

end OwfCommit.CircuitExchange
