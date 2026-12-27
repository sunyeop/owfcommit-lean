import OwfCommit.Circuits.Interactions.ExchangePair

/-! A batch of disjoint pairs. The matrix equation holds in front of
any subsequent circuit. No gates are needed for idle coordinates. -/
namespace OwfCommit.CircuitExchange

open VerifierInputWalk (Steps)
open FiniteGateSet (basis)
open SimulatorCost (run)

variable {p l : ℕ} (u v : Fin l → Fin p)

def batch : List (Fin l) → Bits p → Bits p
  | [], x => x
  | j::rest, x => batch rest (exchange (u j) (v j) x)

theorem batch_then (h : ∀ j, u j ≠ v j) (js : List (Fin l)) (t : Steps p)
    (x : Bits p) (i : Fin (2^p)) :
    run ((js.flatMap fun j => triple (u j) (v j) (h j)) ++ t) i (basis p x) =
      run t i (basis p (batch u v js x)) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.append_assoc,triple_then,ih,batch]

theorem batch_pair (hu : Function.Injective u) (hv : Function.Injective v)
    (separate : ∀ j k, u j ≠ v k) (js : List (Fin l)) (nd : js.Nodup)
    (x : Bits p) (k : Fin l) :
    batch u v js x (u k) = (if k ∈ js then x (v k) else x (u k)) ∧
    batch u v js x (v k) = (if k ∈ js then x (u k) else x (v k)) := by
  induction js generalizing x with
  | nil => simp [batch]
  | cons j js ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨fst,snd⟩ := ih nd (exchange (u j) (v j) x)
    rw [batch,fst,snd]
    by_cases eq : k = j
    · subst k
      simp [fresh,exchange,(separate j j).symm]
    · have a : u k ≠ u j := fun h => eq (hu h)
      have b : v k ≠ v j := fun h => eq (hv h)
      simp [List.mem_cons,eq,exchange,a,b,separate k j,(separate j k).symm]

theorem batch_outside (js : List (Fin l)) (x : Bits p) (i : Fin p)
    (hu : ∀ j, i ≠ u j) (hv : ∀ j, i ≠ v j) : batch u v js x i = x i := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => rw [batch,ih,exchange,ite_eq_right (hu j),ite_eq_right (hv j)]

end OwfCommit.CircuitExchange
