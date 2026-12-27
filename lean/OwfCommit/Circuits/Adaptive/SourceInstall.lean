import OwfCommit.Circuits.Adaptive.Source
import OwfCommit.Circuits.Adaptive.SourceInstallDispatch
import OwfCommit.Circuits.GateLists.NandCompiler

/-!
# Loading an adaptive source alongside a NAND continuation

Only the two-bit source tag selects the deferred preparation and its
history reader. Every other framed read is routed to the original NAND
controller, including off-path queries with unbounded suffixes.
-/
namespace OwfCommit.CircuitAdaptiveSource

open SharedOpeningProgram (Hardware)
open CircuitModel (Network Frame machine boot boot_machine call call_machine)
open CircuitModel.Network (gates_output read_output call_packet)
open CircuitDefer (Program port packet)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmFlush (fits_of_computes)
open StackProgramCompose (Outputs)
open GateStream (encode decode_encode decode_size)

open private OwfCommit.CircuitModel.Network.emitted_bound from OwfCommit.Circuits.Uniform.Network
open private OwfCommit.CircuitDefer.fit OwfCommit.CircuitDefer.from_packet
  from OwfCommit.Circuits.Control.DeferPort

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2300

/-- The source loader treats the leading unary field as the retained
memory width. The deferred history and both work bits are measured. -/
theorem source_output {M : Hardware} {n q s : ℕ} (P : Program q s)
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
    dite_eq_left (OwfCommit.CircuitDefer.fit P),dite_eq_left room,
    CircuitModel.install_eq,OwfCommit.CircuitDefer.from_packet,Option.getD_some]
  rfl

private theorem framed_length {n : ℕ} {w : Message} (h : Frame n w) : 2 ≤ w.length := by
  obtain ⟨tag,tail,two,rfl⟩ := h
  simp [two]

private theorem distinct {w : Message} (flag : w.take 1 = [true]) :
    w.take 2 ≠ [false,false] := by
  intro h
  have e := congrArg (List.take 1) h
  rw [List.take_take,show min 1 2 = 1 by decide,flag] at e
  contradiction

/--
Compile the adaptive source and its NAND continuation into one pair of
finite programs. The continuation retains its own packet size check under
the combined polynomial clock.
-/
theorem Source.install (A : Source) (B : Network) :
    ∃ M : Hardware, A.Installed B.denote (machine M) := by
  obtain ⟨U,O⟩ := (CircuitFeedforward.generated_iff fits).mp A.generated
  have format := WordAlgorithmPair.mk fits U.data (U.bytes fits)
  obtain ⟨G₀,prepare⟩ := WordAlgorithmRelease.machine format (fits_of_computes format fits)
  obtain ⟨R₀,observe⟩ := U.reader fits O
  obtain ⟨G₁,gates⟩ := B.gate_code
  obtain ⟨R₁,read⟩ := B.reader_code
  obtain ⟨G,gateDispatch⟩ := dispatch G₀ G₁
  obtain ⟨R,readDispatch⟩ := dispatch R₀ R₁
  let M : Hardware := ⟨G,R⟩
  refine ⟨M,?_,?_,?_,?_⟩
  · intro n
    apply source_output (M := M) (A.operations n)
    apply gateDispatch n _ _ (framed_length (Frame.source n))
    rw [ite_eq_left (by rfl)]
    exact prepare n
  · intro n h
    apply read_output (M := M)
    have frame := ((Frame.source n).append (List.ofFn h)).append [false,false]
    apply readDispatch n _ _ (framed_length frame)
    rw [ite_eq_left (by rfl)]
    exact observe n h
  · intro n d w f flag
    have out : Outputs G n w (B.gatePacket n w) := by
      apply gateDispatch n w _ (framed_length f)
      rw [ite_eq_right (distinct flag)]
      exact gates n w f
    obtain ⟨em,len⟩ := gates_output (M := M) out
    symm
    change call (B.gates.limit n) d (B.output n w) = _
    rw [← call_machine M n d w _ (OwfCommit.CircuitModel.Network.emitted_bound M n w),em]
    exact call_packet _ _ _ w flag _ len
  · intro n w f tag
    apply read_output (M := M)
    apply readDispatch n w _ (framed_length f)
    rw [ite_eq_right tag]
    exact read n w f

end OwfCommit.CircuitAdaptiveSource
