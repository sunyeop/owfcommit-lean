import OwfCommit.Simulation.Coherent.Layout

/-! A finite controller returning a word of the prescribed width acts by clean XOR on any initial destination register. -/
namespace OwfCommit.CoherentSimulationCompute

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

variable {n o : ℕ} (M : Machine)

theorem decoded (x : Bits n) (r : Bits o)
    (ok : Outputs M n (inputWord n x) (List.ofFn r)) (z : Bits o)
    (u : Bits (qubits M n o)) :
    run (compileAtWidth M n o) (basis _ u) (basis _ (registers M n o x z)) =
      if u = registers M n o x (fun j => Bool.xor (z j) (r j)) then 1 else 0 := by
  let C : ClassicalCode (fun _ => o) := ⟨M,o,0,by simp⟩
  obtain ⟨a,h,e⟩ := ok
  have same : C.eval n x = r := by
    have he := C.eval_valid n x h (by rw [e,List.length_ofFn])
    exact List.ofFn_injective (he.trans e)
  have act := ReversibleOWF.run_entry C n x z u
  rw [same] at act
  exact act

theorem asList (x : Bits n) (z : Bits o) :
    List.ofFn (registers M n o x z) =
      List.ofFn x ++ zeroes ((M.fuel n+1)*ReversibleTransducerStep.width M.program (capacity M n)) ++
        List.ofFn z ++ [false] := by
  let w := (M.fuel n+1)*ReversibleTransducerStep.width M.program (capacity M n)
  change List.ofFn (registers M n o x z) = List.ofFn x ++ zeroes w ++ List.ofFn z ++ [false]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,zeroes_len,List.length_cons,List.length_nil]
    rfl
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp only [List.length_append,List.length_ofFn,zeroes_len,List.length_cons,List.length_nil] at hj
    change (if h : i < n then x ⟨i,h⟩ else
      if h : i < n+w+o ∧ n+w ≤ i then z ⟨i-(n+w),by omega⟩ else false) = _
    by_cases lo : i < n+w+o
    · rw [List.getElem_append_left (by simpa [Nat.add_assoc] using lo)]
      by_cases mid : i < n+w
      · rw [List.getElem_append_left (by simpa using mid)]
        by_cases first : i < n
        · rw [List.getElem_append_left (by simpa using first),List.getElem_ofFn,dite_eq_left first]
        · rw [dite_eq_right first,dite_eq_right (by omega),List.getElem_append_right (by simpa using first)]
          exact (List.getElem_replicate ..).symm
      · rw [dite_eq_right (by omega),dite_eq_left ⟨lo,by omega⟩,
          List.getElem_append_right (by simpa using mid),List.getElem_ofFn]
        congr 1
        exact Fin.ext (by simp)
    · rw [dite_eq_right (by omega),dite_eq_right (by omega),List.getElem_append_right (by simpa [Nat.add_assoc] using lo)]
      simp

end

end OwfCommit.CoherentSimulationCompute
