import OwfCommit.Circuits.Ancillas.Source
import OwfCommit.Circuits.Ancillas.Prepare

/-!
# Installing a source with temporary qubits and a NAND continuation

The printer reads the public size from the unary source request. The loader
uses the retained width even when the preparation allocates more work qubits.
The source tag selects the preparation and its reader. Subsequent requests go
to the continuation.
-/
namespace OwfCommit.CircuitFreshSource.Source

open CircuitAdaptiveSource (request fits dispatch)
open CircuitModel (Network Frame machine call call_machine)
open CircuitModel.Network (read_output gates_output call_packet)
open CircuitStandard (width_iff)
open CircuitInverter (sized_iff)
open FreshAncilla (generated_iff source_output)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmJoin (digits number)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pair head)
open StackProgramCompose (Outputs)
open SharedOpeningProgram (Hardware)
open private OwfCommit.CircuitModel.Network.emitted_bound from OwfCommit.Circuits.Uniform.Network
open private OwfCommit.CircuitAdaptiveSource.framed_length
  OwfCommit.CircuitAdaptiveSource.distinct from OwfCommit.Circuits.Adaptive.SourceInstall

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

variable (A : Source)

theorem request_size : Computes id request (digits id) := by
  have tail : Computes id request (pair id (fun _ => [])) :=
    (WordAlgorithmSlice.drop fits (identity _ _) (number fits 2)).output (fun _ => rfl)
  exact tail.seq (head (fits_of_computes tail fits))

theorem retained : Computes id request (digits A.data) :=
  request_size.seq ((sized_iff _).mp ((width_iff _).mp A.data_width))

/--
Build one finite controller for both stages, preserving the preparation
and the continuation's behavior on the specified framed requests.
-/
theorem install (B : Network) :
    ∃ M : Hardware, A.Installed B.denote (machine M) := by
  obtain ⟨U,O⟩ := (generated_iff fits).mp A.generated
  have format := WordAlgorithmPair.mk fits A.retained (U.bytes fits)
  obtain ⟨G₀,prepare⟩ := WordAlgorithmRelease.machine format (fits_of_computes format fits)
  obtain ⟨R₀,observe⟩ := FreshAncilla.reader U fits O
  obtain ⟨G₁,gates⟩ := B.gate_code
  obtain ⟨R₁,read⟩ := B.reader_code
  obtain ⟨G,gateDispatch⟩ := dispatch G₀ G₁
  obtain ⟨R,readDispatch⟩ := dispatch R₀ R₁
  let M : Hardware := ⟨G,R⟩
  refine ⟨M,?_,?_,?_,?_⟩
  · intro n
    apply source_output (M := M) (A.operations n)
    apply gateDispatch n _ _ (OwfCommit.CircuitAdaptiveSource.framed_length (Frame.source n))
    rw [ite_eq_left (by rfl)]
    exact prepare n
  · intro n h
    apply read_output (M := M)
    have frame := ((Frame.source n).append (List.ofFn h)).append [false,false]
    apply readDispatch n _ _ (OwfCommit.CircuitAdaptiveSource.framed_length frame)
    rw [ite_eq_left (by rfl)]
    exact observe n h
  · intro n d w f flag
    have out : Outputs G n w (B.gatePacket n w) := by
      apply gateDispatch n w _ (OwfCommit.CircuitAdaptiveSource.framed_length f)
      rw [ite_eq_right (OwfCommit.CircuitAdaptiveSource.distinct flag)]
      exact gates n w f
    obtain ⟨em,len⟩ := gates_output (M := M) out
    symm
    change call (B.gates.limit n) d (B.output n w) = _
    rw [← call_machine M n d w _ (OwfCommit.CircuitModel.Network.emitted_bound M n w),em]
    exact call_packet _ _ _ w flag _ len
  · intro n w f tag
    apply read_output (M := M)
    apply readDispatch n w _ (OwfCommit.CircuitAdaptiveSource.framed_length f)
    rw [ite_eq_right tag]
    exact read n w f

end OwfCommit.CircuitFreshSource.Source
