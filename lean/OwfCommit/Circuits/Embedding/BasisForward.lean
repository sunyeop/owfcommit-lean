import OwfCommit.Circuits.Embedding.BasisAssembly
import OwfCommit.Circuits.Embedding.BasisLaw
import OwfCommit.Circuits.Embedding.BasisAction
import OwfCommit.Circuits.Embedding.BasisRandom

/-!
# Exact simulation by a unitary gate-list inverter

The same list is used for all images and all branches of the internal
Hadamard tape. The active quantum word on a basis tape is computed from
the source network. No gate at evaluation time can inspect that tape
except through its ordinary quantum wires.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open CircuitInverter (Inverter Sized Input)
open VerifierInputWalk (Steps)
open UniformInverter (backend)
open FairTapeMachine (Code append)
open SimulatorCost (run)
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600

variable {d : ℕ → ℕ} (A : Inverter) (M : Machine)

def branch (n : ℕ) (y : Bits (d n)) (z : Bits (A.coins n)) : Steps (A.qubits n) :=
  (A.circuit (n,List.ofFn y ++ List.ofFn z)).word

theorem controlled (H : Writes A M) (n : ℕ) (y : Bits (d n)) (z : Bits (A.coins n)) :
    let W := fixed M (A.qubits n) (ports d A.coins n) (A.sites n)
    let u := input (A.qubits n) (spare A d M n) (payload (d := d) (c := A.coins) n y z)
    run W * insert u = insert u * run (branch (d := d) A n y z) := by
  let x : Input := (n,List.ofFn y ++ List.ofFn z)
  exact action M (A.qubits n) (ports d A.coins n) (A.sites n)
    (payload (d := d) (c := A.coins) n y z) (A.circuit x).word (word_le A x)
    (H x _ _ (payload_list (d := d) (c := A.coins) n y z))

theorem ofArray_run (D : Sized d) (H : Writes A M) :
    (ofArray A d M D).run = A.run d := by
  funext n y
  have e := randomized (header (d := d) n y)
    (fixed M (A.qubits n) (ports d A.coins n) (A.sites n))
    (branch (d := d) A n y) (controlled (d := d) A M H n y)
  refine (congrArg (PMF.map (A.layout.read n (A.qubits n))) e).trans ?_
  rw [PMF.map_bind,Inverter.run]
  apply congrArg (PMF.bind _)
  funext z
  rw [Inverter.execute,CircuitBorn.born_word]
  rfl

theorem of_network (D : Sized d) : ∃ B : Family d, B.run = A.run d := by
  obtain ⟨N,h⟩ := controller A
  exact ⟨_,ofArray_run A N D h⟩

/-- The hypothesis for circuits with basis input already rules out
every inverter admitted by the original finite-control model. -/
theorem of_code (D : Sized d) (C : Code backend d) :
    ∃ B : Family d, B.run = C.run := by
  obtain ⟨B,e⟩ := of_network (CircuitInverter.ofCode C) D
  exact ⟨B,e.trans (CircuitInverter.ofCode_run C)⟩

end
end OwfCommit.CircuitBasis
