import V19CoherentProofLoad

/-! Copy the final one-bit verdict to the first workspace position, as read by the physical match projector. -/
namespace OwfCommit.V19CoherentProofReport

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from NativeResponseSectors

def two (a b : Bool) : Bits 2 := ![a,b]

theorem copied (a : Bool) (b : Bits 2) :
    run report (basis _ b) (basis _ (two false a)) = if b = two a a then 1 else 0 := by
  have eq : Function.update (two false a) 0 (Bool.xor (two false a 0) (two false a 1)) = two a a := by
    funext i
    fin_cases i <;> simp [two]
  simpa [report,run,eq] using (cnot_entry 1 0 (by decide) b (two false a))

variable (B : Setup) (M : Machine)

def payload (a : Bool) (z : Bits (bank B)) := bits (outputs B) (a :: List.ofFn z)

theorem payload_list (a : Bool) (z : Bits (bank B)) :
    List.ofFn (payload B a z) = a :: List.ofFn z := by
  exact of_bits (by simp [outputs,Nat.add_comm])

def answer (a : Bool) := payload B a (zeros (bank B))

variable {d : ℕ} (dim : 2^B.p = d) (x : Bits B.c)
    {hist : List (Bits B.k)} (len : hist.length = B.t)

include len in
theorem sync (i : Fin d) (a : Bool) :
    Sync (readout B M) (List.ofFn (two false a)) (List.ofFn (two a a))
      (desc (atState B M dim false x B.t hist (answer B a) i))
      (desc (atState B M dim a x B.t hist (answer B a) i)) := by
  let middle := input B x B.t hist ++ zeroes (work B M)
  let tail := List.ofFn (zeros (bank B)) ++ [false,false]
  have bitsEq := ((finish tail).part (n := 1) [a] [a] rfl rfl).gap middle
    (show middle.length = reads B + work B M by
      unfold middle
      rw [List.length_append,input_length B le_rfl x len.le,zeroes_len])
  have pair := (bitsEq.part (n := 1) [false] [a] rfl rfl).gap (lead B dim i) (lead_length ..)
  have view (x y : Bool) : List.ofFn (two x y) = [x,y] := rfl
  rw [desc_state B M dim false x le_rfl len.le,desc_state B M dim a x le_rfl len.le,view,view]
  simpa only [readout,traceWord,answer,payload_list,tail,middle,List.append_assoc,List.cons_append,
    List.nil_append] using pair

include len in
theorem copy (a : Bool) :
    run (observe B M) * insert (atState B M dim false x B.t hist (answer B a)) =
      insert (atState B M dim a x B.t hist (answer B a)) := by
  ext b i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  exact V19CoherentProofScatter.transfer (sync B M dim x len i a) _ _ _ (copied a) b

include len in
theorem verdict (a : Bool) (ok : V19CoherentProofLoad.Ready B M x B.t hist (answer B a)) :
    run (conclude B M) * insert (atState B M dim false x B.t hist (zeros _)) =
      insert (atState B M dim a x B.t hist (answer B a)) := by
  rw [conclude,run_append,Matrix.mul_assoc,V19CoherentProofLoad.write B M dim x le_rfl len.le _ ok,
    copy B M dim x len]

end

end OwfCommit.V19CoherentProofReport
