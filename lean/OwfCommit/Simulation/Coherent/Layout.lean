import OwfCommit.Simulation.Coherent.Shape

/-! Route a clean classical computation, a controlled quantum word, the unary counter, and the final match bit without ever touching the two reserved prefix wires. -/
namespace OwfCommit.CoherentSimulationLayout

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
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (B : Setup) (M : Machine)

def processor : Map := .skip (2+B.p+1) (.use (localWidth B M) .stop)

def readout : Map := .skip (2+B.p) (.use 1 (.skip (reads B + work B M) (.use 1 .stop)))

def counter (j : ℕ) : Map := .skip (2+B.p+1+B.header.length+j) (.use 1 .stop)

abbrev before (j : ℕ) := 1 + B.header.length + (B.t+1) + B.c + j*B.k
abbrev after (j : ℕ) := (B.t-(j+1))*B.k + work B M + 1

def quantum (j : ℕ) : Map :=
  .skip 2 (.use B.p (.skip (before B j) (.use B.k
    (.skip (after B M j) (.use (bank B + 2) .stop)))))

theorem processor_width : (processor B M).width = localWidth B M := by
  simp [processor,Map.width]

theorem processor_span : (processor B M).span ≤ physical B M := by
  simp only [processor,Map.span,physical,workspace]; omega

theorem readout_width : (readout B M).width = 2 := rfl

theorem readout_span : (readout B M).span ≤ physical B M := by
  simp only [readout,Map.span,physical,work_eq,outputs]; omega

theorem counter_width (j : ℕ) : (counter B j).width = 1 := rfl

theorem counter_span (j : Fin B.t) : (counter B j.val).span ≤ physical B M := by
  simp only [counter,Map.span,physical,work_eq,reads]
  omega

theorem quantum_width (j : ℕ) :
    (quantum B M j).width = B.p+B.k+bank B+2 := by
  simp only [quantum,Map.width]; omega

theorem quantum_span (j : Fin B.t) : (quantum B M j.val).span ≤ physical B M := by
  simp only [quantum,Map.span,physical,work_eq,before,after,reads,outputs,Nat.sub_mul,Nat.succ_mul]
  have h := Nat.mul_le_mul_right B.k j.isLt
  rw [Nat.succ_mul] at h
  omega

def toggle : Steps 1 := [stepOf (.x 0)]

def report : Steps 2 := [stepOf (.cnot 1 0 (by decide))]

def load : Steps (physical B M) :=
  rename ((processor B M).wire (processor_width B M) (processor_span B M))
    (compileAtWidth M (reads B) (outputs B))

def advance (j : Fin B.t) : Steps (physical B M) :=
  rename ((counter B j.val).wire (counter_width B j.val) (counter_span B M j)) toggle

def applyGates (j : Fin B.t) : Steps (physical B M) :=
  rename ((quantum B M j.val).wire (quantum_width B M j.val) (quantum_span B M j))
    (layer (B.p+B.k) B.k)

def observe : Steps (physical B M) :=
  rename ((readout B M).wire (readout_width B M) (readout_span B M)) report

def stage (j : Fin B.t) := load B M ++ applyGates B M j ++ load B M ++ advance B M j

def conclude := load B M ++ observe B M

end

end OwfCommit.CoherentSimulationLayout
