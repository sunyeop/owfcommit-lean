import OwfCommit.Strings.External.BridgeSecurity
import OwfCommit.Theorems

/-! Generating a public length in binary suffices for both efficiency
and security. A choice from two polynomial schedules need not have
a generator and still satisfies the security conclusions. -/
namespace OwfCommit.LengthBridge.Checks

open UniformWordMachine (Machine copyMachine copyMachine_run)
open UniformInverter (backend)
open ProtocolConstructionEndpoint (protocol)
open StringCommitment (Generated Binding Correct Efficient)
open StringHiding (Hiding)

-- The ordinary copy transducer handles the empty input as well.
example : Generated id := by
  apply generated_iff_length.mpr
  refine ⟨copyMachine, fun n => ?_⟩
  have size : (List.replicate n true).length = n := List.length_replicate
  exact ⟨_, copyMachine_run n _ size.le, size⟩

-- A two-bit index in the reduction does not determine the schedule.
example : ∃ m : ℕ → ℕ, (∀ n, 2 ≤ m n ∧ m n ≤ 3) ∧
    (∀ n, Nat.clog 2 (m n + 1) = 2) ∧ ¬Generated m := by
  obtain ⟨m, choice, _, width, no, _⟩ := bounded_counterexample
  refine ⟨m, fun n => ?_, width, no⟩
  rcases choice n with h | h <;> omega

variable {d : ℕ → ℕ} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original backend d) f)

example (m : ℕ → ℕ) (poly : ∃ C k : ℕ, ∀ n, m n ≤ C * (n+1)^k)
    (M : Machine) (run : ∀ n, ∃ r, M.run n (List.replicate n true) = some r ∧
      PermutationIndexDivide.value r.output = m n) :
    Efficient (protocol hf) m ∧ Correct (protocol hf) m ∧
      Hiding (protocol hf) m ∧ Binding (protocol hf) m :=
  Theorems.string_commitment hf (generated_iff_binary.mpr ⟨poly, M, run⟩)

example (p q : Polynomial ℕ) (select : ℕ → Bool) :
    let m := fun n => if select n then p.eval n else q.eval n
    PublicLengthCosts (protocol hf) m ∧ Correct (protocol hf) m ∧
      Hiding (protocol hf) m ∧ Binding (protocol hf) m := by
  let lengths := fun (i : Bool) n => (if i then p else q).eval n
  refine strings_of_cover hf lengths (fun i => StringCommitment.polynomial_length _) ?_
  intro n
  exact ⟨select n, by cases select n <;> rfl⟩

example : ∃ m : ℕ → ℕ, StrictMono m ∧ ¬Efficient (protocol hf) m ∧
    PublicLengthCosts (protocol hf) m ∧ Correct (protocol hf) m ∧
    Hiding (protocol hf) m ∧ Binding (protocol hf) m := by
  obtain ⟨m, mono, _, _, no, rest⟩ := separation hf
  exact ⟨m, mono, no, rest⟩

end OwfCommit.LengthBridge.Checks
