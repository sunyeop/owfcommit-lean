import OwfCommit.Opening.TerminalCircuit.Family
import OwfCommit.Opening.TerminalCircuit.Code

/-! The measured plan is the literal suffix of the cryptographic
experiment. The terminal subroutine is the reversible implementation
of the selected two-bit opening arm. -/
namespace OwfCommit.TerminalCircuitTrial

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open CoherentSimulationShape (Setup physical bits of_bits zeroes)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300
open ArgumentReduction NativeSenderOpening ProverInstruments GraphInteraction HamiltonianProtocol
open ArgumentImplementationProgram (EndInput)
open ArgumentImplementationJobs (gateBytes)
open SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open NPStreamSource (Frame)
open SenderMachine (memory width)
open TerminalCircuitSupport (Seen)
open TerminalCircuitSuffix (script historyWidth calls Output)
open NPRowCodec (encodeTranscript)
open TerminalCircuitTicket (Ticket)
open GraphAccessBasic (pos Traces)
open ProverInitializationRow (Public)
open TerminalCircuitUniform (Generated)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open OpeningRequestBudget (queryLimit)
open ArgumentImplementationFields (parameter transcript)

set_option allowUnsafeReducibility true in
attribute [local reducible] NPGenerator.install SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

attribute [local irreducible] ProtocolGrid.schedule

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)
local notation "key" => I.wire

local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len₀" => @uniformGenerator_polynomial R
local notation "P" => PublicTheorem.protocol key f
local notation "rule" => ExchangeGrammar.rule key f
local notation "E" => EndInput D key f A
local notation "N" => (fun i : E => i.n)
local notation "T" => (fun i : E => i.x.transcript)
local notation "C₀" => (fun i : E => (i.x.control : Word))
local notation "V" => gateBytes N T C₀
local notation "Q" => (fun i : E => width A.toHardware i.n)
local notation "L" => (fun i : E => historyWidth A P i.n)

local notation "addr" => TerminalCircuitSite.slot D key f A
local notation "g" => TerminalCircuitSite.saved D key f A
local notation "steps₀" => TerminalCircuitSite.steps D key f A
local notation "J" => Ticket L steps₀
local notation "script₀" => TerminalCircuitSite.source D key f A
local notation "out" => TerminalCircuitSite.outcome D key f A

open TerminalCircuitSite (slots describe present parse Parsed)
open TerminalCircuitTicket (scale)
open TerminalCircuitPlan (Job Short Covers)
open TerminalCircuitEmit (Writes)
open TerminalCircuitFamily (zTest Valid Reads)
open TerminalCircuitCode (branch generated fields fit execute)
open TerminalCircuitRelease (header)
open TerminalCircuitMarker (Ready)
open TerminalCircuitLocal (test)

local notation "V₀" => TerminalCircuitTicket.key (e := L) (t := steps₀) V
local notation "arm₀" => branch (I := I) (f := f) D A

def job (M : Machine) (i : E) : Job (Q i) (L i) (steps₀ i) where
  calls := (script₀ i).plan
  test x h := test (arm₀ ⟨i,x,h⟩) M (header (V₀ ⟨i,x,h⟩))

local notation "jobs" => job (I := I) (f := f) D A

theorem valid (M : Machine) : Valid (jobs M) :=
  fun i => TerminalCircuitSuffix.valid A P i.n (g i) i.x.transcript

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
  obtain ⟨M,h⟩ := TerminalCircuitRelease.issue arm₀ Z.fit G₀ Z.large
  exact ⟨M,h,TerminalCircuitEmit.write M Z.fit G₀⟩

end
end OwfCommit.TerminalCircuitTrial
