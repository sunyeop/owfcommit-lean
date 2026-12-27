import OwfCommit.Opening.TerminalCircuit.Site
import OwfCommit.Opening.TerminalCircuit.Choose
import OwfCommit.Arguments.Implementation.Count
import OwfCommit.Protocol.HonestImplementation.Width

/-! Uniform evaluation of the measured suffix and terminal arms from
the actual reached terminal requests. -/
namespace OwfCommit.TerminalCircuitCode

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
local notation "liveFrame" => TerminalCircuitSite.saved D key f A
local notation "steps₀" => TerminalCircuitSite.steps D key f A
local notation "J" => Ticket L steps₀
local notation "script₀" => TerminalCircuitSite.source D key f A
local notation "out" => TerminalCircuitSite.outcome D key f A

open TerminalCircuitSite (slots describe shape present parse Parsed)
open ProverInitializationRow (packRows)
open ProverInitializationPacket (packValue)
open ProverInitializationRepeat (Info)
open TerminalCircuitTicket (scale)
open TerminalCircuitRow (arm)
open TerminalCircuitArm (Arm)
open TerminalCircuitTicket (Fields)
open TerminalCircuitPlan (Short)

include C W in
theorem fit : Fits N V := by
  have idx : Poly id I.length := (HonestImplementationWidth.hash_sizes C).1
  have hash : Poly id F.input := (HonestImplementationWidth.hash_sizes C).2.1
  exact ArgumentImplementationProgram.input_fits D key f A
    (OpeningRequestBudget.requests_polynomial D key f A (idx.add hash) hash
      (HonestImplementationWidth.polynomial W))

include C W in
theorem fields : Fields N V Q L steps₀ := by
  have F₀ := fit (f := f) D C W A
  have S := parse D key f A id F₀ (identity _ _)
  have N₀ : Computes N V (digits N) := S.security
  have runs := HonestImplementationPrograms.build f C W F₀ N₀
  have widthCode := ProverInitializationAccess.memoryWidth A.toHardware F₀ N₀
  have K := plus F₀ (fuel F₀ N₀ A.gates.coefficient A.gates.degree) runs.recvCoins
  have B := ProverInitializationStore.edge_count (es := fun i : E => (liveFrame i).remaining) F₀ S.fields.suffix
  exact ⟨F₀,present D key f A,N₀,widthCode,K,times F₀ B (plus F₀ (number F₀ 1) runs.total)⟩

variable {X : Type} {r : X → ℕ} {u : X → Word} (s : X → EndInput D I.wire f A)

theorem count (F₀ : Fits r u) (N₀ : Computes r u (digits fun i => (s i).n)) :
    Computes r u (digits fun i => slots D key f A (s i)) := by
  have H := ArgumentImplementationCount.vertices D A F₀ N₀
  have L₀ := ArgumentImplementationCount.coinCount D A F₀ N₀
  apply VerifierQueryBinary.power F₀ L₀
  apply ((const _ 2).mul ((size F₀ H).pow 2)).mono
  intro i
  have pos : 0 < NPGenerator.vertices U gen D len₀ A (s i).n := by
    unfold NPGenerator.vertices
    positivity
  exact ShiftedTargetHash.paddedSize_le_twice (pow_pos pos 2)

include hf C W in
theorem execute (h : ∀ i, History (historyWidth A (PublicTheorem.protocol I.wire f) (s i).n))
    (F₀ : Fits r u) (S : Parsed D key f A r u s) (H : Tape r u h) :
    Info r u (fun _ => packValue packRows) (fun i => script₀ (s i)) h := by
  have Z := TerminalCircuitFields.updateRows (g := fun i => (liveFrame (s i)).earlier)
    (e := fun i => (liveFrame (s i)).edge) F₀ S.fields.vertices S.fields.earlier
    S.fields.selected S.transcript
  exact ProverInitializationList.compile hf C W A (es := fun i => (liveFrame (s i)).remaining)
    (t := fun i => Function.update (liveFrame (s i)).earlier (liveFrame (s i)).edge (s i).x.transcript)
    F₀ S.pub S.fields.suffix Z S.fields.control H

def branch (z : J) : Arm (Q z.i) :=
  arm A P z.i.n (liveFrame z.i) (addr z.i) (out z.i z.h.val) z.x

set_option maxHeartbeats 2700000 in
include hf C W in
theorem generated :
    Generated (X := J) (p := fun z => Q z.i) (scale N) (TerminalCircuitTicket.key V) (branch (I := I) (f := f) D A) := by
  let a : J → E := Ticket.i
  have Z := fields (f := f) D C W A
  have Y := Z.split.1
  have S := parse D key f A a Z.fit Y
  have R₀ := execute D hf C W A a (fun z => z.h.val) Z.fit S Z.split.2.2
  exact TerminalCircuitChoose.generate (X := J) (n := fun z => z.i.n)
    (r := scale N) (u := TerminalCircuitTicket.key V) (g := fun z : J => liveFrame z.i) (m := fun z => slots D key f A z.i)
    hf C W A (fun z => addr z.i) (fun z => out z.i z.h.val) Ticket.x Z.fit S.pub
    (Y.seq (Z.width.restrict a)) (count D A a Z.fit S.security) S.index Z.split.2.1 R₀.value
    (fun z => (shape D key f A z.i).1)

end
end OwfCommit.TerminalCircuitCode
