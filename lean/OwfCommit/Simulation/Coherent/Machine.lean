import OwfCommit.Simulation.Coherent.Fields
import OwfCommit.Circuits.Arithmetic.Emit

/-! One fixed controller produces the selection tape and the terminal validity bit for every round and every history. -/
namespace OwfCommit.CoherentSimulationMachine

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open AdaptiveVerifierProgram (Program)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes bytes_length)
open RoundScheduleControl (slot steps)
open RoundSchedule (schedule)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open GuessCircuitCost (Round)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open RoundInputCodeInput (roomFor)
open SimulatorCoinsBits (width)
open scoped Classical
open CoherentSimulationInput
open CoherentSimulationAligned (request markers)
open CoherentSimulationReport (payload_list answer)
open CoherentSimulationPad (zeros)
open WordAlgorithmRelease (literal)
open VerifierInputList (Commands)
open HonestImplementationCases (Bit)
open FiniteGateSet (RawStep)
open CoherentSimulationFields (contents)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

section Generic
variable {X : Type} {r : X → ℕ} {u : X → Word} (B : X → Setup)
    (F : Fits r u) (Q : Computes r u (digits fun w => (B w).p))
    (K : Computes r u (digits fun w => (B w).k))

include F Q K in
theorem emitRequest {l : X → List RawStep} (L : Commands r u l) :
    Computes r u (fun w => List.ofFn (request (B w) (l w))) := by
  have T := GateStreamCodeMask.record F (plus F Q K) K L
  apply (cat F (literal F [false]) T).output
  intro w
  simp only [request,payload_list,markers,GateStreamCodeLaw.stored,List.cons_append,List.nil_append]

include F Q K in
theorem emitAnswer {a : X → Bool} (L : Bit r u a) :
    Computes r u (fun w => List.ofFn (answer (B w) (a w))) := by
  have N := GateStreamCodeLayer.extent F (plus F Q K) K
  have T := WordAlgorithmTable.bits F N (g := fun w => zeros (bank (B w)))
    (literal (GateArithmeticTable.room F N) [false])
  apply (cat F L T).output
  intro w
  simp only [answer,payload_list,List.cons_append,List.nil_append]
end Generic

variable {A : Program} {Q : BitProtocol}

def response (z : View A Q) : Word :=
  if z.hist.length < (B z).t then
    List.ofFn (request (B z) (gatesOf ((schedule A Q z.J z.x).word z.hist)))
  else List.ofFn (answer (B z) ((schedule A Q z.J z.x).accept z.hist))

theorem ready (M : Machine) (ok : ∀ z : View A Q, Outputs M (r z) (u z) (response z))
    (J : Round) : ComputesPlan (setup A Q J) M (schedule A Q J) := by
  constructor
  · intro x h lt
    let z : View A Q := ⟨J,x,h,[],by rw [List.append_nil]; exact lt.le⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    simp only [u,tape,z,List.append_nil] at eq
    exact eq
  · intro x h lt y
    let z : View A Q := ⟨J,x,h,[y],by rw [List.length_append,List.length_singleton]; exact lt⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    exact eq
  · intro x h endTime
    let z : View A Q := ⟨J,x,h,[],by rw [List.append_nil]; exact endTime.le⟩
    have eq := ok z
    rw [response,ite_eq_right (show ¬ z.hist.length < (B z).t from Nat.not_lt.mpr endTime.ge)] at eq
    simp only [u,tape,z,List.append_nil,endTime] at eq
    exact eq

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)

local notation "P" => PublicTheorem.protocol I.wire f

include hf C W in
theorem compute : Computes (@r A P) u response := by
  have inp := fits A P
  have bound := scale A P
  have R := (field A P).1
  let j := fun z : View A P => z.J
  have L := R.compose (f := j) RoundInputCodeInput.qubits bound
  have K := R.compose (f := j) (RoundScheduleEndpoint.slotWidth A) bound
  have T := R.compose (f := j) (RoundScheduleEndpoint.count f C W) bound
  have N := R.compose (f := j) (SimulatorCoinsRound.fairWidth f C W) bound
  obtain ⟨V,D,E⟩ := contents (A := A) (Q := P) T N K
  obtain ⟨cmd,ans⟩ := RoundScheduleEndpoint.controller (J := j) (v := View.x)
    (hist := View.hist) hf C W A inp bound R V D E
  exact iteWord inp (natLt inp E T) (emitRequest B inp L K cmd) (emitAnswer B inp L K ans)

include hf C W in
theorem uniform :
    ∃ M : Machine, ∀ J, ComputesPlan (setup A P J) M (schedule A P J) := by
  obtain ⟨M,ok⟩ := GateArithmeticEmit.release (fits A P) (compute hf C W A)
  exact ⟨M,ready M ok⟩

end

end OwfCommit.CoherentSimulationMachine
