import OwfCommit.Circuits.Printing.FixedSecurity
import OwfCommit.Circuits.Printing.Shared
import OwfCommit.Circuits.Printing.Advance

/-!
# Choosing circuit gate lists before interaction

The source, commitment sender and graph prover use the security parameter
alone. The verifier's public clock also accounts for the graph and the input
register. At a fixed clock, neither the repetition index nor the current
query changes the verifier's gate list.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitAdaptiveSource (request)
open AdaptiveSender (Input)
open SharedOpeningProgram (Hardware)
open InputSizedVerifier (native)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400

theorem Origin.ready (A : Origin) : Advance A.circuit id CircuitAdaptiveSource.request :=
  boot_ready A.uniform

namespace Window

def Box.Before {q : ℕ → ℕ} (B : Box q) :=
  Advance B.circuit (Input.n (c := B.coefficient) (k := B.degree)) word

theorem Box.ready {q : ℕ → ℕ} (B : Box q) : B.Before :=
  advance B.uniform (size B.coefficient B.degree) length

/--
At a fixed security parameter, two arbitrary incoming messages give
exactly the same circuit width and gate list after input clipping.
-/
theorem Box.same_circuit_at_parameter {q : ℕ → ℕ} (B : Box q) (n : ℕ) (w z : Message) :
    let x := B.clip n w
    let y := B.clip n z
    (⟨_,B.circuit.device (word x).length⟩ : (m : ℕ) × Cslib.Quantum.Circuit m) =
      ⟨_,B.circuit.device (word y).length⟩ :=
  (Advance.same B.ready (B.clip n w) (B.clip n z) rfl).2

end Window

namespace Verifier

def Before (V : Verifier) :=
  Advance V.circuit (AdaptiveVerifier.size (c := V.coefficient) (k := V.degree))
    V.form.word

theorem ready (V : Verifier) (h : V.form = .padded) : V.Before := by
  unfold Before
  rw [h]
  exact advance V.uniform (Window.size V.coefficient V.degree)
    (Sized.length (Form.room (c := V.coefficient) (k := V.degree)))

/--
Equal public sizes determine identical verifier circuits, including the
number of wires. The values on the basis wires may differ.
-/
theorem same_circuit_of_equal_size {V : Verifier} (H : V.Before) (x y : V.Domain)
    (h : AdaptiveVerifier.size x = AdaptiveVerifier.size y) :
    (⟨_,V.circuit.device (V.form.word x).length⟩ : (m : ℕ) × Cslib.Quantum.Circuit m) =
      ⟨_,V.circuit.device (V.form.word y).length⟩ :=
  (Advance.same H x y h).2

end Verifier

structure Before (P : BitProtocol) : Prop where
  senders : ∀ A : Window.FixedBit, Advance A.first.circuit id CircuitAdaptiveSource.request ∧ A.later.Before
  provers : ∀ R (A : Window.Station R), Advance A.first.circuit id CircuitAdaptiveSource.request ∧ A.later.Before
  finite : ∀ N : Hardware, ∃ V : Verifier,
    V.form = .padded ∧ V.Before ∧ V.Implements N ∧ V.Sessions P N
  laws : ∀ T : Verifier.RoundLaw, (∃ N : Hardware, Verifier.law P native N = T) ↔
    ∃ V : Verifier, V.form = .padded ∧ V.Before ∧
      Verifier.law P CircuitContinuation.programs V.port = T

/--
The sender and prover can precompute their initialization and continuation
circuits. Each finite verifier admits a padded implementation whose gate
list is fixed at a given public clock and whose observed rounds agree with
its unguarded execution.
-/
theorem fixed_lists {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) : Before (protocol hf) := by
  refine ⟨fun A => ⟨A.first.ready,A.later.ready⟩,fun _ A => ⟨A.first.ready,A.later.ready⟩,?_,?_⟩
  · intro N
    obtain ⟨V,h,p,s⟩ := Verifier.at_clock hf N
    exact ⟨V,h,V.ready h,p,s⟩
  · intro T
    constructor
    · rintro ⟨N,rfl⟩
      obtain ⟨V,h,_,s⟩ := Verifier.at_clock hf N
      exact ⟨V,h,V.ready h,(Verifier.law_eq_iff _ V N).mpr s⟩
    · rintro ⟨V,_,_,rfl⟩
      obtain ⟨N,_,h⟩ := V.unguarded
      exact ⟨N,((Verifier.law_eq_iff _ V N).mpr (h _)).symm⟩

end
end OwfCommit.PrintedCircuit.Static
