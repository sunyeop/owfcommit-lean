import V19CoherentProofLayout

/-! Advance one counter wire and preserve the full quantum history including the most recent environment. -/
namespace OwfCommit.V19CoherentProofCounter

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

def off : Bits 1 := fun _ => false
def onBit : Bits 1 := fun _ => true

theorem toggled (b : Bits 1) : run toggle (basis _ b) (basis _ off) =
    if b = onBit then 1 else 0 := by
  have eq : Function.update off (0 : Fin 1) (!off 0) = onBit := by
    funext i
    fin_cases i
    simp [off,onBit]
  simpa [toggle,run,eq] using (x_entry 0 b off)

theorem count_before (B : Setup) (j : Fin B.t) :
    clock B j.val = List.replicate j.val true ++ false :: zeroes (B.t-j.val) := by
  rw [clock,show B.t+1-j.val = B.t-j.val+1 by omega,zeroes,List.replicate_succ]
  rfl

theorem count_after (B : Setup) (j : Fin B.t) :
    clock B (j.val+1) = List.replicate j.val true ++ true :: zeroes (B.t-j.val) := by
  rw [clock,Nat.add_sub_add_right,List.replicate_add,List.append_assoc]
  rfl

variable {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d) (x : Bits B.c) (j : Fin B.t)
    {hist : List (Bits B.k)} (len : hist.length ≤ B.t)

include len in
theorem sync (i : Fin d) :
    Sync (counter B j.val) (List.ofFn off) (List.ofFn onBit)
      (desc (atState B M dim false x j.val hist (zeros _) i))
      (desc (atState B M dim false x (j.val+1) hist (zeros _) i)) := by
  let headBits := lead B dim i ++ [false] ++ B.header ++ List.replicate j.val true
  let tail := zeroes (B.t-j.val) ++ List.ofFn x ++ bytes hist ++ zeroes ((B.t-hist.length)*B.k) ++
    zeroes (work B M) ++ List.ofFn (zeros (outputs B)) ++ [false,false]
  have h := ((finish tail).part (n := 1) [false] [true] rfl rfl).gap headBits
    (show headBits.length = 2+B.p+1+B.header.length+j.val by simp [headBits]; omega)
  have first : List.ofFn off = [false] := rfl
  have last : List.ofFn onBit = [true] := rfl
  rw [desc_state B M dim false x j.isLt.le len,desc_state B M dim false x j.isLt len,first,last]
  simpa only [counter,headBits,tail,traceWord,input,count_before,count_after,List.append_assoc,
    List.cons_append,List.nil_append] using h

include len in
theorem tick :
    run (advance B M j) * insert (atState B M dim false x j.val hist (zeros _)) =
      insert (atState B M dim false x (j.val+1) hist (zeros _)) := by
  ext b i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  exact V19CoherentProofScatter.transfer (sync B M dim x j len i) _ _ _ toggled b

end

end OwfCommit.V19CoherentProofCounter
