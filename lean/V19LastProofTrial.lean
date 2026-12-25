import V19LastProofFamily
import V19LastProofCode

/-! The measured plan is the literal suffix of the cryptographic
experiment. The terminal subroutine is the reversible implementation
of the selected two-bit opening arm. -/
namespace OwfCommit.V19LastProofTrial

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19CoherentProofShape (Setup physical bits of_bits zeroes)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300
open ArgumentReduction NativeSenderOpening ProverInstruments GraphInteraction HamiltonianProtocol
open V19BridgeProofProgram (EndInput)
open V19BridgeProofJobs (gateBytes)
open V19SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19NPStreamSource (Frame)
open V19UniformSender (memory width)
open V19LastProofSupport (Seen)
open V19LastProofSuffix (script historyWidth calls Output)
open V19NPRowCodec (encodeTranscript)
open V19LastProofTicket (Ticket)
open V19GuardProofBasic (pos Traces)
open V19BootProofRow (Public)
open V19LastProofUniform (Generated)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19OpeningRequestBudget (queryLimit)
open V19BridgeProofFields (parameter transcript)

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

attribute [local irreducible] V19Grid.schedule

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)
local notation "key" => I.wire

local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len₀" => @uniformGenerator_polynomial R
local notation "P" => V19PublicTheorem.protocol key f
local notation "rule" => V19Abort.rule key f
local notation "E" => EndInput D key f A
local notation "N" => (fun i : E => i.n)
local notation "T" => (fun i : E => i.x.transcript)
local notation "C₀" => (fun i : E => (i.x.control : Word))
local notation "V" => gateBytes N T C₀
local notation "Q" => (fun i : E => width A.toHardware i.n)
local notation "L" => (fun i : E => historyWidth A P i.n)

local notation "addr" => V19LastProofSite.slot D key f A
local notation "g" => V19LastProofSite.saved D key f A
local notation "steps₀" => V19LastProofSite.steps D key f A
local notation "J" => Ticket L steps₀
local notation "script₀" => V19LastProofSite.source D key f A
local notation "out" => V19LastProofSite.outcome D key f A

open V19LastProofSite (slots describe present parse Parsed)
open V19LastProofTicket (scale)
open V19LastProofPlan (Job Short Covers)
open V19LastProofEmit (Writes)
open V19LastProofFamily (zTest Valid Reads)
open V19LastProofCode (branch generated fields fit execute)
open V19LastProofRelease (header)
open V19LastProofMarker (Ready)
open V19LastProofLocal (test)

local notation "V₀" => V19LastProofTicket.key (e := L) (t := steps₀) V
local notation "arm₀" => branch (I := I) (f := f) D A

def job (M : Machine) (i : E) : Job (Q i) (L i) (steps₀ i) where
  calls := (script₀ i).plan
  test x h := test (arm₀ ⟨i,x,h⟩) M (header (V₀ ⟨i,x,h⟩))

local notation "jobs" => job (I := I) (f := f) D A

theorem valid (M : Machine) : Valid (jobs M) :=
  fun i => V19LastProofSuffix.valid A P i.n (g i) i.x.transcript

include hf C W in
theorem reads (M : Machine) : Reads (jobs M) N V := by
  intro X s r u h H _ Y T₀
  exact (execute D hf C W A s h H (parse D key f A s H Y) T₀).gates

def Correct (M : Machine) : Prop := ∀ z : J, Ready (arm₀ z) M (header (V₀ z))

include hf C W in
theorem compile :
    ∃ M : Machine, Correct (I := I) (f := f) D A M ∧
      Writes (scale N) V₀ (zTest (jobs M)) := by
  have Z := fields (f := f) D C W A
  have G₀ := generated D hf C W A
  obtain ⟨M,h⟩ := V19LastProofRelease.issue arm₀ Z.fit G₀ Z.large
  exact ⟨M,h,V19LastProofEmit.write M Z.fit G₀⟩

end
end OwfCommit.V19LastProofTrial
