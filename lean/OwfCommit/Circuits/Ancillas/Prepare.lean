import OwfCommit.Circuits.Ancillas.Generator
import OwfCommit.Circuits.Adaptive.SourceInstall

/-!
# Preparing a persistent prefix with a measured work register

The source packet announces only the retained width. Its forward
instructions act on the full deferred circuit, including the temporary
qubits, the classical history and the two clean work wires.
-/
namespace OwfCommit.FreshAncilla

open SharedOpeningProgram (Hardware)
open CircuitModel (machine boot boot_machine)
open CircuitModel.Network (gates_output)
open CircuitAdaptiveSource (request)
open CircuitDefer (Program packet)
open WordAlgorithmPair (pack pack_len)
open StackProgramCompose (Outputs)
open GateStream (encode decode_encode decode_size)

open private OwfCommit.CircuitModel.Network.emitted_bound from OwfCommit.Circuits.Uniform.Network
open private OwfCommit.FreshAncilla.fit OwfCommit.FreshAncilla.from_packet
  from OwfCommit.Circuits.Ancillas.Generator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2300

theorem source_output {M : Hardware} {n q w s : ℕ} (P : Program (q+w) s)
    (writes : Outputs M.gates n (request n) (pack q (encode (packet P)))) :
    (machine M).source n = ⟨q,port P⟩ := by
  obtain ⟨em,len⟩ := gates_output (M := M) writes
  have room : (packet P).size ≤ M.gates.fuel n := by
    apply (decode_size (decode_encode _)).trans
    rw [pack_len] at len
    omega
  have parse : GraphWire.readUnary (pack q (encode (packet P))) =
      some (q,encode (packet P)) := GraphWire.readUnary_prefix ..
  unfold request at em
  rw [← boot_machine M n _ (OwfCommit.CircuitModel.Network.emitted_bound M n _),em]
  simp only [boot,Option.bind_eq_bind,Option.bind_some,parse,decode_encode,
    dite_eq_left (OwfCommit.FreshAncilla.fit P),dite_eq_left room,
    CircuitModel.install_eq,OwfCommit.FreshAncilla.from_packet,Option.getD_some]
  rfl

end OwfCommit.FreshAncilla
