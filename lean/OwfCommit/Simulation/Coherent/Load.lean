import OwfCommit.Simulation.Coherent.Compute

/-! On every well-formed memory row the controller computes and erases the prescribed result with no residual work. -/
namespace OwfCommit.CoherentSimulationLoad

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

variable {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d)

def xorBits {n : ℕ} (x y : Bits n) := fun i => Bool.xor (x i) (y i)

def Ready (x : Bits B.c) (j : ℕ) (h : List (Bits B.k)) (z : Bits (outputs B)) : Prop :=
  Outputs M (reads B) (GateStream.unary (reads B) ++ input B x j h) (List.ofFn z)

variable (x : Bits B.c) {j : ℕ} (hj : j ≤ B.t)
    {h : List (Bits B.k)} (hh : h.length ≤ B.t)

abbrev reg (x : Bits B.c) (j : ℕ) (h : List (Bits B.k)) (z : Bits (outputs B)) :=
  registers M (reads B) (outputs B) (bits _ (input B x j h)) z

include hj hh in
theorem desc_reg (z : Bits (outputs B)) :
    List.ofFn (reg B M x j h z) = input B x j h ++ zeroes (work B M) ++ List.ofFn z ++ [false] := by
  rw [reg,CoherentSimulationCompute.asList,of_bits (input_length B hj x hh)]

include hj hh in
theorem sync (a : Bool) (i : Fin d) (z y : Bits (outputs B)) :
    Sync (processor B M) (List.ofFn (reg B M x j h z)) (List.ofFn (reg B M x j h y))
      (desc (atState B M dim a x j h z i)) (desc (atState B M dim a x j h y i)) := by
  have m := ((finish [false]).part (List.ofFn (reg B M x j h z)) (List.ofFn (reg B M x j h y))
    (show _ = localWidth B M from List.length_ofFn) List.length_ofFn).gap
      (lead B dim i ++ [a]) (show _ = 2+B.p+1 by simp)
  simp only [desc_state B M dim a x hj hh,processor,desc_reg B M x hj hh,traceWord,
    List.append_nil,List.append_assoc,List.cons_append,List.nil_append] at m ⊢
  exact m

include hj hh in
theorem change (a : Bool) (z y : Bits (outputs B)) (ok : Ready B M x j h y) :
    run (load B M) * insert (atState B M dim a x j h z) =
      insert (atState B M dim a x j h (xorBits z y)) := by
  have result : Outputs M (reads B) (inputWord (reads B) (bits (reads B) (input B x j h)))
      (List.ofFn y) := by
    rw [inputWord,of_bits (input_length B hj x hh)]
    exact ok
  ext b i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  exact CoherentSimulationScatter.transfer (sync B M dim x hj hh a i z (xorBits z y)) _ _ _
    (CoherentSimulationCompute.decoded M _ y result z) b

include hj hh in
theorem write (y : Bits (outputs B)) (ok : Ready B M x j h y) :
    run (load B M) * insert (atState B M dim false x j h (zeros _)) =
      insert (atState B M dim false x j h y) := by
  rw [change B M dim x hj hh false _ y ok]
  have eq : xorBits (zeros _) y = y := by funext i; simp [xorBits,zeros]
  rw [eq]

include hj hh in
theorem erase (y : Bits (outputs B)) (ok : Ready B M x j h y) :
    run (load B M) * insert (atState B M dim false x j h y) =
      insert (atState B M dim false x j h (zeros _)) := by
  rw [change B M dim x hj hh false _ y ok]
  have eq : xorBits y y = zeros _ := by funext i; simp [xorBits,zeros]
  rw [eq]

end

end OwfCommit.CoherentSimulationLoad
