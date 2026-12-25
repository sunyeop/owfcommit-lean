import V19LastProofTicket
import V19LastProofRow
import V19LastProofParse
import V19BridgeProofProgram
import V19BridgeProofSlot
import V19BootProofList

/-! Every reached external request determines a slot and a saved graph
frame. The public payload recovers their fields and the updated traces
using the same routines for all reached requests. -/
namespace OwfCommit.V19LastProofSite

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
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R)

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

open private OwfCommit.V19NPNativeCompiler.rounds_pos from V19NPNativeCompiler

def slots (i : E) := V19NPGenerator.slots U gen D len₀ A i.n

def slot (i : E) : Fin (slots D key f A i) :=
  Classical.choose (V19LastProofMachine.recover D key f A i.n i.x i.hit)

def saved (i : E) : Frame Message :=
  Classical.choose (Classical.choose_spec (V19LastProofMachine.recover D key f A i.n i.x i.hit))

local notation "addr" => slot D key f A
local notation "g" => saved D key f A

theorem describe (i : E) :
    i.x.control = V19OpeningLiveSend.encode i.n (memory A.toHardware i.n) (g i) ∧
      Seen U D A P i.n gen rule (addr i).val (g i) i.x.transcript i.x.state :=
  Classical.choose_spec (Classical.choose_spec (V19LastProofMachine.recover D key f A i.n i.x i.hit))

theorem shape (i : E) :
    (edgeOrder (g i).graph.vertices)[(addr i).val]? = some (g i).edge ∧
    (g i).edge ∉ (g i).remaining :=
  V19LastProofSupport.shape U D A P i.n gen rule
    (OwfCommit.V19NPNativeCompiler.rounds_pos key f i.n) (describe D key f A i).2

def steps (i : E) := calls P i.n (g i)

def source (i : E) := script A P i.n (g i) i.x.transcript

def outcome (i : E) (h : History (historyWidth A P i.n)) := (source D key f A i).value h

theorem present (i : E) : i.n ≤ (V i).length := by
  simp only [gateBytes,V19BridgeProofCode.payload,V19GateStream.unary,List.length_append,
    List.length_replicate]
  omega

variable {X : Type} {r : X → ℕ} {u : X → Word} (s : X → EndInput D key f A)

structure Parsed (r : X → ℕ) (u : X → Word) (s : X → E) : Prop where
  security : Computes r u (digits fun i => (s i).n)
  fields : V19LastProofParse.Fields r u (fun i => g (s i))
  transcript : V19RoutineProofHistory.History r u (fun i => (s i).x.transcript)

theorem parse (h : Fits r u) (Y : Computes r u (fun i => V (s i))) :
    Parsed D key f A r u s := by
  let n := fun i => (s i).n
  let tr := fun i => (s i).x.transcript
  let c := fun i => ((s i).x.control : Word)
  have H : Computes r u (fun i =>
      V19GateStream.unary (n i) ++ (encodeTranscript (tr i) ++ GraphWire.frame (c i))) :=
    Y.output fun _ => List.append_assoc ..
  obtain ⟨J,R₀⟩ := parameter h H
  obtain ⟨T₀,M₀⟩ := transcript h R₀
  have M : Computes r u (fun i => GraphWire.frame (c i) ++ []) :=
    M₀.output fun _ => (List.append_nil _).symm
  have control : Computes r u (fun i =>
      V19OpeningLiveSend.encode (n i) (memory A.toHardware (n i)) (g (s i))) :=
    (project h M).1.output fun i => (describe D key f A (s i)).1
  have legal (i : X) : V19LastProofMetadata.Legal (n i) (g (s i)) :=
    V19LastProofMetadata.legal D key f A _ (s i).x (s i).hit _ (describe D key f A (s i)).1
  exact ⟨J,V19LastProofParse.parse h legal J control,V19LastProofFields.recordOf h T₀⟩

theorem Parsed.pub (S : Parsed D key f A r u s) :
    Public r u (fun i => (s i).n) (fun i => (g (s i)).statement)
      (fun i => (g (s i)).graph) (fun i => (g (s i)).repetition) :=
  ⟨S.security,S.fields.statement,S.fields.vertices,S.fields.adjacency,S.fields.repetition⟩

theorem Parsed.index (S : Parsed D key f A r u s) :
    Computes r u (digits fun i => (addr (s i)).val) :=
  numEq S.fields.selected (fun i => (V19BridgeProofSlot.index (shape D key f A (s i)).1).symm)

end
end OwfCommit.V19LastProofSite
