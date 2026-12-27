import OwfCommit.Simulation.Coherent.Report
import OwfCommit.Circuits.AdaptiveControl.AdaptivePhysicalStream

/-! The controlled layer sees exactly the private register, one fresh outcome slot, the programmed controls and two clean wires. -/
namespace OwfCommit.CoherentSimulationAligned

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open VerifierInputLoad (instructions gatesOf cast_raw)
open CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open RoundSchedulePlan (pad bytes Plan)
open StackProgramCode (Word)
open ProverResponseLaw (insert)
open CanonicalFlagCoordinates (basis_append_val)
open GateStream (rawStep)
open scoped Classical
open CoherentSimulationPad (zeros memory port port_basis port_inj ports widen widened_code entry slice pad_index)
open CoherentSimulationPlace (Map Sync)
open CoherentSimulationScatter (desc)
open GateStreamCodeLayer (sizeOfBank layer)
open GateStreamCodeLaw (program)
open UniformWordMachine (Machine)
open ReversibleOWF (qubits capacity registers compileAtWidth)
open CoherentSimulationShape (Setup bank reads outputs work localWidth workspace physical zeroes of_zero
  zeroes_add zeroes_len clock clock_length input input_length traceWord trace_length lead lead_length
  atState desc_state local_eq work_eq bits of_bits place)
open CircuitWiring (rename)
open CoherentSimulationPlace (finish)
open CoherentSimulationLayout
open StackProgramCompose (Outputs)
open UniformInverter (inputWord ClassicalCode)
open CoherentSimulationReport (payload payload_list answer)
open CoherentSimulationLoad (Ready)
open CoherentSimulationColumn (recorded)
open CoherentSimulationScatter (put aligned run_put)
open AdaptiveInstructionLayer (sector)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.AdaptiveInstructionLayer.coord_at from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer

open private OwfCommit.AdaptivePhysicalStream.bits_zero from OwfCommit.Circuits.AdaptiveControl.AdaptivePhysicalStream

variable {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d)
    (x : Bits B.c) (h : List (Bits B.k)) (lt : h.length < B.t) (c : List RawStep)

abbrev markers := program (B.p+B.k) B.k c
abbrev request := payload B false (markers B c)

abbrev localPort (v : Bits B.k) := recorded dim v B.k c

abbrev widePort (v : Bits B.k) :=
  atState B M dim false x h.length (h ++ [v]) (request B c)

theorem local_bits (v : Bits B.k) (i : Fin d) :
    desc (localPort B dim c v i) = List.ofFn (memory dim i) ++ List.ofFn v ++
      List.ofFn (markers B c) ++ [false,false] := by
  change desc (sector (B.p+B.k) (markers B c) (port dim v i)) = _
  rw [port_basis]
  have eq := OwfCommit.AdaptiveInstructionLayer.coord_at (markers B c) false (Fin.append (memory dim i) v)
  rw [OwfCommit.AdaptivePhysicalStream.bits_zero] at eq
  unfold sector
  rw [eq,CoherentSimulationScatter.desc_at,List.ofFn_fin_append,List.ofFn_fin_append,List.ofFn_fin_append]
  rfl

def firstGap := false :: (B.header ++ clock B h.length ++ List.ofFn x ++ bytes h)

def secondGap := zeroes ((B.t-(h.length+1))*B.k) ++ zeroes (work B M) ++ [false]

include lt in
theorem first_length : (firstGap B x h).length = before B h.length := by
  simp only [firstGap,List.length_cons,List.length_append,clock_length B lt.le,
    RoundSchedulePlan.bytes_length,List.length_ofFn,before]
  omega

theorem second_length : (secondGap B M h).length = after B M h.length := by
  simp only [secondGap,List.length_append,List.length_cons,zeroes_len,List.length_nil,after]

include lt in
theorem wide_bits (v : Bits B.k) (i : Fin d) :
    desc (widePort B M dim x h c v i) =
      [false,false] ++ List.ofFn (memory dim i) ++ firstGap B x h ++ List.ofFn v ++ secondGap B M h ++
        (List.ofFn (markers B c) ++ [false,false]) := by
  have len : (h ++ [v]).length ≤ B.t := by simpa using lt
  rw [widePort,desc_state B M dim false x lt.le len]
  simp only [lead,traceWord,input,request,payload_list,firstGap,secondGap,bytes,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.length_cons,List.length_nil,
    List.append_assoc,List.cons_append,List.nil_append]

include lt in
theorem sync (u v : Bits B.k) (i j : Fin d) :
    Sync (quantum B M h.length) (desc (localPort B dim c u i)) (desc (localPort B dim c v j))
      (desc (widePort B M dim x h c u i)) (desc (widePort B M dim x h c v j)) := by
  let z := List.ofFn (markers B c) ++ [false,false]
  have len : z.length = bank B+2 := by simp [z,markers,bank]
  have s := ((finish []).part z z len len).gap (secondGap B M h) (second_length B M h)
  have t := (s.part (n := B.k) (List.ofFn u) (List.ofFn v) List.length_ofFn List.length_ofFn).gap
    (firstGap B x h) (first_length B x h lt)
  have m := (t.part (n := B.p) (List.ofFn (memory dim i)) (List.ofFn (memory dim j))
    List.length_ofFn List.length_ofFn).gap (n := 2) [false,false] rfl
  rw [local_bits,local_bits,wide_bits B M dim x h lt,wide_bits B M dim x h lt]
  simpa only [quantum,z,List.append_assoc,List.append_nil] using m

end

end OwfCommit.CoherentSimulationAligned
