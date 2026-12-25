import V19LastProofSite
import V19LastProofChoose
import V19BridgeProofCount
import V19HonestProofWidth

/-! Uniform evaluation of the measured suffix and terminal arms from
the actual reached terminal requests. -/
namespace OwfCommit.V19LastProofCode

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
local notation "liveFrame" => V19LastProofSite.saved D key f A
local notation "steps₀" => V19LastProofSite.steps D key f A
local notation "J" => Ticket L steps₀
local notation "script₀" => V19LastProofSite.source D key f A
local notation "out" => V19LastProofSite.outcome D key f A

open V19LastProofSite (slots describe shape present parse Parsed)
open V19BootProofRow (packRows)
open V19BootProofPacket (packValue)
open V19BootProofRepeat (Info)
open V19LastProofTicket (scale)
open V19LastProofRow (arm)
open V19LastProofArm (Arm)
open V19LastProofTicket (Fields)
open V19LastProofPlan (Short)

include C W in
theorem fit : Fits N V := by
  have idx : Poly id I.length := (V19HonestProofWidth.hash_sizes C).1
  have hash : Poly id F.input := (V19HonestProofWidth.hash_sizes C).2.1
  exact V19BridgeProofProgram.input_fits D key f A
    (V19OpeningRequestBudget.requests_polynomial D key f A (idx.add hash) hash
      (V19HonestProofWidth.polynomial W))

include C W in
theorem fields : Fields N V Q L steps₀ := by
  have F₀ := fit (f := f) D C W A
  have S := parse D key f A id F₀ (identity _ _)
  have N₀ : Computes N V (digits N) := S.security
  have runs := V19HonestProofPrograms.build f C W F₀ N₀
  have widthCode := V19BootProofAccess.memoryWidth A.toHardware F₀ N₀
  have K := plus F₀ (fuel F₀ N₀ A.gates.coefficient A.gates.degree) runs.recvCoins
  have B := V19BootProofStore.edge_count (es := fun i : E => (liveFrame i).remaining) F₀ S.fields.suffix
  exact ⟨F₀,present D key f A,N₀,widthCode,K,times F₀ B (plus F₀ (number F₀ 1) runs.total)⟩

variable {X : Type} {r : X → ℕ} {u : X → Word} (s : X → EndInput D I.wire f A)

theorem count (F₀ : Fits r u) (N₀ : Computes r u (digits fun i => (s i).n)) :
    Computes r u (digits fun i => slots D key f A (s i)) := by
  have H := V19BridgeProofCount.vertices D A F₀ N₀
  have L₀ := V19BridgeProofCount.coinCount D A F₀ N₀
  apply V19QueryProofBinary.power F₀ L₀
  apply ((const _ 2).mul ((size F₀ H).pow 2)).mono
  intro i
  have pos : 0 < V19NPGenerator.vertices U gen D len₀ A (s i).n := by
    unfold V19NPGenerator.vertices
    positivity
  exact ShiftedTargetHash.paddedSize_le_twice (pow_pos pos 2)

include hf C W in
theorem execute (h : ∀ i, History (historyWidth A (V19PublicTheorem.protocol I.wire f) (s i).n))
    (F₀ : Fits r u) (S : Parsed D key f A r u s) (H : Tape r u h) :
    Info r u (fun _ => packValue packRows) (fun i => script₀ (s i)) h := by
  have Z := V19LastProofFields.updateRows (g := fun i => (liveFrame (s i)).earlier)
    (e := fun i => (liveFrame (s i)).edge) F₀ S.fields.vertices S.fields.earlier
    S.fields.selected S.transcript
  exact V19BootProofList.compile hf C W A (es := fun i => (liveFrame (s i)).remaining)
    (t := fun i => Function.update (liveFrame (s i)).earlier (liveFrame (s i)).edge (s i).x.transcript)
    F₀ S.pub S.fields.suffix Z S.fields.control H

def branch (z : J) : Arm (Q z.i) :=
  arm A P z.i.n (liveFrame z.i) (addr z.i) (out z.i z.h.val) z.x

set_option maxHeartbeats 2700000 in
include hf C W in
theorem generated :
    Generated (X := J) (p := fun z => Q z.i) (scale N) (V19LastProofTicket.key V) (branch (I := I) (f := f) D A) := by
  let a : J → E := Ticket.i
  have Z := fields (f := f) D C W A
  have Y := Z.split.1
  have S := parse D key f A a Z.fit Y
  have R₀ := execute D hf C W A a (fun z => z.h.val) Z.fit S Z.split.2.2
  exact V19LastProofChoose.generate (X := J) (n := fun z => z.i.n)
    (r := scale N) (u := V19LastProofTicket.key V) (g := fun z : J => liveFrame z.i) (m := fun z => slots D key f A z.i)
    hf C W A (fun z => addr z.i) (fun z => out z.i z.h.val) Ticket.x Z.fit S.pub
    (Y.seq (Z.width.restrict a)) (count D A a Z.fit S.security) S.index Z.split.2.1 R₀.value
    (fun z => (shape D key f A z.i).1)

end
end OwfCommit.V19LastProofCode
