import OwfCommit.Circuits.Embedding.BasisEmit
import OwfCommit.Circuits.Embedding.BasisUniform
import OwfCommit.Circuits.Embedding.BasisHadamard

/-!
# From a uniformly switched array to one static physical gate list

The bank is calculated by a reversible machine, used as the gate
selector, then cleared. The prelude applies H to the reserved wires.
The input does not occur anywhere in the description produced by the
polynomially clocked writer.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open CircuitInverter (Inverter Sized sized_iff)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes)
open WordAlgorithmSub (minus)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable (A : Inverter) (d : ℕ → ℕ) (M : Machine)

abbrev spare (n : ℕ) := extra M (A.qubits n) (ports d A.coins n) (A.sites n)

def assembled (n : ℕ) :
    Steps (A.qubits n + (ports d A.coins n + spare A d M n)) :=
  List.append (hadamards (A.qubits n) (headWidth d n) (A.coins n) (spare A d M n))
    (fixed M (A.qubits n) (ports d A.coins n) (A.sites n))

theorem assembly (D : Sized d) :
    Sized (spare A d M) ∧ Commands id (digits id) (fun n => (assembled A d M n).map rawStep) := by
  have F := publicFits
  have N := (sized_iff _).mp (head_sized D)
  have C := (sized_iff _).mp A.coins_uniform
  have I := (sized_iff _).mp (ports_sized D A.coins_uniform)
  have Q := (sized_iff _).mp A.qubits_uniform
  have T := (sized_iff _).mp (sized_sites A)
  obtain ⟨W,U⟩ := uniform M F Q I T
  have H : Computes id (digits id) (digits (spare A d M)) := by
    apply (minus F (minus F W Q) I).output
    intro n
    apply congrArg ones
    dsimp only [width,spare]
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  refine ⟨(sized_iff _).mpr H,?_⟩
  have G := WordAlgorithmList.concatenate F (hadamards_uniform F Q N C H) U
  apply G.output
  intro n
  dsimp only
  apply congrArg (WordAlgorithmSequence.serial GateStream.encodeStep)
  exact (List.map_append (f := rawStep)
    (l₁ := hadamards (A.qubits n) (headWidth d n) (A.coins n) (spare A d M n))
    (l₂ := fixed M (A.qubits n) (ports d A.coins n) (A.sites n))).symm

theorem assemble (D : Sized d) :
    ∃ G : Machine, ∀ n, Outputs G n (ones n)
      (describe (d n) (A.coins n) (A.qubits n) (spare A d M n) (assembled A d M n)) := by
  obtain ⟨S,U⟩ := assembly A d M D
  exact write (assembled A d M) D A.coins_uniform A.qubits_uniform S U

def ofArray (D : Sized d) : Family d where
  reserve := A.coins
  data := A.qubits
  ancilla := spare A d M
  readout := A.layout
  word := assembled A d M
  writer := (assemble A d M D).choose
  emits := (assemble A d M D).choose_spec

end
end OwfCommit.CircuitBasis
