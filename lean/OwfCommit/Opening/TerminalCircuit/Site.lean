import OwfCommit.Opening.TerminalCircuit.Ticket
import OwfCommit.Opening.TerminalCircuit.Row
import OwfCommit.Opening.TerminalCircuit.Parse
import OwfCommit.Arguments.Implementation.Program
import OwfCommit.Arguments.Implementation.Slot
import OwfCommit.Arguments.Initialization.List

/-! Every reached external request determines a slot and a saved graph
frame. The public payload recovers their fields and the updated traces
using the same routines for all reached requests. -/
namespace OwfCommit.TerminalCircuitSite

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
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (A : Program R)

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

open private OwfCommit.NPNativeCompiler.rounds_pos from OwfCommit.Arguments.Provers.NativeCompiler

def slots (i : E) := NPGenerator.slots U gen D len₀ A i.n

def slot (i : E) : Fin (slots D key f A i) :=
  Classical.choose (TerminalCircuitMachine.recover D key f A i.n i.x i.hit)

def saved (i : E) : Frame Message :=
  Classical.choose (Classical.choose_spec (TerminalCircuitMachine.recover D key f A i.n i.x i.hit))

local notation "addr" => slot D key f A
local notation "g" => saved D key f A

theorem describe (i : E) :
    i.x.control = OpeningLiveSend.encode i.n (memory A.toHardware i.n) (g i) ∧
      Seen U D A P i.n gen rule (addr i).val (g i) i.x.transcript i.x.state :=
  Classical.choose_spec (Classical.choose_spec (TerminalCircuitMachine.recover D key f A i.n i.x i.hit))

theorem shape (i : E) :
    (edgeOrder (g i).graph.vertices)[(addr i).val]? = some (g i).edge ∧
    (g i).edge ∉ (g i).remaining :=
  TerminalCircuitSupport.shape U D A P i.n gen rule
    (OwfCommit.NPNativeCompiler.rounds_pos key f i.n) (describe D key f A i).2

def steps (i : E) := calls P i.n (g i)

def source (i : E) := script A P i.n (g i) i.x.transcript

def outcome (i : E) (h : History (historyWidth A P i.n)) := (source D key f A i).value h

theorem present (i : E) : i.n ≤ (V i).length := by
  simp only [gateBytes,ArgumentImplementationCode.payload,GateStream.unary,List.length_append,
    List.length_replicate]
  omega

variable {X : Type} {r : X → ℕ} {u : X → Word} (s : X → EndInput D key f A)

structure Parsed (r : X → ℕ) (u : X → Word) (s : X → E) : Prop where
  security : Computes r u (digits fun i => (s i).n)
  fields : TerminalCircuitParse.Fields r u (fun i => g (s i))
  transcript : WordAlgorithmHistory.History r u (fun i => (s i).x.transcript)

theorem parse (h : Fits r u) (Y : Computes r u (fun i => V (s i))) :
    Parsed D key f A r u s := by
  let n := fun i => (s i).n
  let tr := fun i => (s i).x.transcript
  let c := fun i => ((s i).x.control : Word)
  have H : Computes r u (fun i =>
      GateStream.unary (n i) ++ (encodeTranscript (tr i) ++ GraphWire.frame (c i))) :=
    Y.output fun _ => List.append_assoc ..
  obtain ⟨J,R₀⟩ := parameter h H
  obtain ⟨T₀,M₀⟩ := transcript h R₀
  have M : Computes r u (fun i => GraphWire.frame (c i) ++ []) :=
    M₀.output fun _ => (List.append_nil _).symm
  have control : Computes r u (fun i =>
      OpeningLiveSend.encode (n i) (memory A.toHardware (n i)) (g (s i))) :=
    (project h M).1.output fun i => (describe D key f A (s i)).1
  have legal (i : X) : TerminalCircuitMetadata.Legal (n i) (g (s i)) :=
    TerminalCircuitMetadata.legal D key f A _ (s i).x (s i).hit _ (describe D key f A (s i)).1
  exact ⟨J,TerminalCircuitParse.parse h legal J control,TerminalCircuitFields.recordOf h T₀⟩

theorem Parsed.pub (S : Parsed D key f A r u s) :
    Public r u (fun i => (s i).n) (fun i => (g (s i)).statement)
      (fun i => (g (s i)).graph) (fun i => (g (s i)).repetition) :=
  ⟨S.security,S.fields.statement,S.fields.vertices,S.fields.adjacency,S.fields.repetition⟩

theorem Parsed.index (S : Parsed D key f A r u s) :
    Computes r u (digits fun i => (addr (s i)).val) :=
  numEq S.fields.selected (fun i => (ArgumentImplementationSlot.index (shape D key f A (s i)).1).symm)

end
end OwfCommit.TerminalCircuitSite
