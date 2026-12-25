import V19CoherentProofReport
import V19AdaptivePhysicalStream

/-! The controlled layer sees exactly the private register, one fresh outcome slot, the programmed controls and two clean wires. -/
namespace OwfCommit.V19CoherentProofAligned

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19DecodeProofWalk (Steps)
open V19DecodeProofLoad (instructions gatesOf cast_raw)
open V19CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open V19ScheduleProofPlan (pad bytes Plan)
open V19StackProofCode (Word)
open ProverResponseLaw (insert)
open V19CanonicalFlagCoordinates (basis_append_val)
open V19GateStream (rawStep)
open scoped Classical
open V19CoherentProofPad (zeros memory port port_basis port_inj ports widen widened_code entry slice pad_index)
open V19CoherentProofPlace (Map Sync)
open V19CoherentProofScatter (desc)
open V19SelectProofLayer (sizeOfBank layer)
open V19SelectProofLaw (program)
open V19UniformWordMachine (Machine)
open V19ReversibleOWF (qubits capacity registers compileAtWidth)
open V19CoherentProofShape (Setup bank reads outputs work localWidth workspace physical zeroes of_zero
  zeroes_add zeroes_len clock clock_length input input_length traceWord trace_length lead lead_length
  atState desc_state local_eq work_eq bits of_bits place)
open V19WireProof (rename)
open V19CoherentProofPlace (finish)
open V19CoherentProofLayout
open V19StackProofCompose (Outputs)
open V19UniformInverter (inputWord ClassicalCode)
open V19CoherentProofReport (payload payload_list answer)
open V19CoherentProofLoad (Ready)
open V19CoherentProofColumn (recorded)
open V19CoherentProofScatter (put aligned run_put)
open V19AdaptiveInstructionLayer (sector)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19AdaptiveInstructionLayer.coord_at from V19AdaptiveInstructionLayer

open private OwfCommit.V19AdaptivePhysicalStream.bits_zero from V19AdaptivePhysicalStream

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
  have eq := OwfCommit.V19AdaptiveInstructionLayer.coord_at (markers B c) false (Fin.append (memory dim i) v)
  rw [OwfCommit.V19AdaptivePhysicalStream.bits_zero] at eq
  unfold sector
  rw [eq,V19CoherentProofScatter.desc_at,List.ofFn_fin_append,List.ofFn_fin_append,List.ofFn_fin_append]
  rfl

def firstGap := false :: (B.header ++ clock B h.length ++ List.ofFn x ++ bytes h)

def secondGap := zeroes ((B.t-(h.length+1))*B.k) ++ zeroes (work B M) ++ [false]

include lt in
theorem first_length : (firstGap B x h).length = before B h.length := by
  simp only [firstGap,List.length_cons,List.length_append,clock_length B lt.le,
    V19ScheduleProofPlan.bytes_length,List.length_ofFn,before]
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

end OwfCommit.V19CoherentProofAligned
