import V19BootProofEarlier
import V19BootProofSend
import V19BridgeProofZero

/-! Uniform generation of the source, including both independent
selections, and the observed report on the first external message. -/
namespace OwfCommit.V19BootProofLaunch

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit byTest casesOf defaultCase)
open V19HonestProofBits (len)
open V19BootProofScript (History Script readout)
open V19ScheduleProofPlan (bytes bytes_length)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions gatesOf)
open V19FiniteGateSet (basis)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open V19UniformSender (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false


open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19BootProofRow (Public vector table packRows Edges whereAt)
open V19BootProofTape (Tape)
open V19BootProofPacket (packValue Present)
open V19BootProofRepeat (Clocked Info)
open V19GuardProofBasic (Traces pos edge_pos)
open V19DecodeProofReport (save)
attribute [local irreducible] V19Grid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => V19PublicTheorem.protocol I.wire f


variable {X : Type} {r k n j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {e : ∀ i, Edge (G i).vertices} {t : ∀ i, Commitments (G i).vertices}
    {s : X → Transcript} {h : ∀ i, History (k i)}
    {z : ∀ i, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n i))}


open V19OpeningLiveSend (encode graphQuery)
open V19NPStreamSource (Frame)
open V19RoutineProofFind (tag Found present recover)
open V19BootProofAllocation (slotWidth prefixSteps rowSteps)
open V19BootProofPrefix (span before partialRow prior)
open V19BootProofRound (duration stride)
open V19SharedOpeningProgram (uniformFamily uniformGenerators uniformGenerator_polynomial)
open SequentialSoundness (logSquaredRounds)
open V19NPOnlineSchedule (decode)
open V19UniformDirectedCompiler (Compiler)

variable (front : Compiler R)
local notation "red" => front.toBinary.toReduction


open V19BootProofSend (Reply response external trial)
open V19BootProofCoins (fair)
open V19BootProofChannel (channel start)
open V19BridgeProofObserve (packet packetEncoding)
open V19SharedOpening (reportFrame decodeReport)

def write : Reply → Word
  | none => []
  | some (m,c) => true :: reportFrame m c

@[simp] theorem decode_write (o : Reply) : decodeReport (write o) = o := by
  rcases o with _|⟨m,c⟩
  · rfl
  · exact V19SharedOpening.decodeReport_frame m c

theorem packet_write (n d : ℕ) (s : Frame Word) (o : Reply) :
    packet n d s o = write (response n d s o) := by
  rcases o with _ | ⟨m,c⟩ <;> rfl

theorem emit {b : X → Frame Word} (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u (fun i => encode (n i) (memory A.toHardware (n i)) (b i))) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => external A (n i) (k i) (b i)) h := by
  let q := fun i => graphQuery (n i) (memory A.toHardware (n i)) (b i) []
  let o := fun i => (channel A.toHardware (n i) (k i) (q i)).value (h i)
  have R := V19BridgeProofQuery.separate input V
  have Q := V19BridgeProofQuery.Parts.invoke (t := fun _ => []) input R
    (literal input (V19NPRowCodec.encodeTranscript []))
  have D := V19BootProofAccess.send A.toHardware (q := q) input N Q H
  exact ⟨D.gates,(packetEncoding (o := o) input R D.value).output (fun _ => packet_write ..)⟩

theorem dispatch {o : X → Option (Frame Word)} (input : Fits r u) (N : Computes r u (digits n))
    (O : Found r u (fun i => encode (n i) (memory A.toHardware (n i))) o) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i =>
      (o i).elim (Script.pure none) (external A (n i) (k i))) h := by
  apply V19BootProofBind.casesInfo (o := o) input (present input O)
  · intro Y p b eq
    have D := input.restrict p
    have V := recover (o := fun i => o (p i)) D (O.restrict p) eq
    simp only [eq,Option.elim_some]
    exact emit A (b := b) D (N.restrict p) V (H.restrict p)
  · intro Y p eq
    simp only [eq,Option.elim_none]
    exact ⟨literal (input.restrict p) [false],literal (input.restrict p) []⟩

include hf C W in
theorem sourceInfo (input : Fits r u) (N : Computes r u (digits n)) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => V19BootProofAllocation.source red A P (n i) (k i)) h := by
  let L := number input 1
  have Q := V19BootProofAccess.memoryWidth A.toHardware input N
  have E := V19BridgeProofCount.coinCount red A input N
  have T := V19BootProofAccess.tape input Q E H
  let cc := fun i => V19NPGenerator.coinCount (uniformFamily R) (@uniformGenerators R) red
    (@uniformGenerator_polynomial R) A (n i)
  let z := fun i => (fair (width A.toHardware (n i)) (k i) (cc i)).value ((h i).take 1)
  have V := V19BridgeProofZero.slot red A (z := z) input N
    (V19BootProofAccess.tape input Q E (H.first input L)).value
  have F := H.rest input L
  have U := V19BootProofAccess.source A.toHardware input N F
  have B := (V19BootProofAccess.source A.toHardware input N (F.first input L)).value
  unfold V19BootProofAllocation.source
  apply V19BootProofBind.bind input L H T
  apply V19BootProofBind.bind input L F U
  exact V19BootProofEarlier.compile hf C W A front input N B V (F.rest input L)

include C W in
theorem prefixClock (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => prefixSteps red A P (n i)) := by
  let b := (V19BootProofAllocation.top red A).val
  have L := number input 1
  have Y := fuel input N b.1 b.2
  have Z := (V19HonestProofPrograms.build f C W input N).total
  have S := times input (power input Y 2) (plus input L Z)
  have T := V19BridgeProofCount.rounds input N
  exact plus input (times input T (plus input L (plus input S L))) S

include C W in
theorem slot (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => slotWidth red A P (n i)) := by
  have Q := fuel input N A.gates.coefficient A.gates.degree
  have Y := (V19HonestProofPrograms.build f C W input N).recvCoins
  have T := V19BridgeProofCount.rounds input N
  have V := V19BridgeProofCount.coinCount red A input N
  exact plus input (plus input (plus input (plus input (number input 1) Q) Y) T) V

include C W in
theorem ticks (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => 1+(1+(1+prefixSteps red A P (n i)))) := by
  have L := number input 1
  exact plus input L (plus input L (plus input L (prefixClock (f := f) C W A front input N)))

include hf C W in
theorem compile (input : Fits r u) (N : Computes r u (digits n)) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => trial red A P (n i) (k i)) h := by
  let S := fun i => V19BootProofAllocation.source red A P (n i) (k i)
  let l := fun i => 1+(1+(1+prefixSteps red A P (n i)))
  have L := ticks (f := f) C W A front input N
  have Q := sourceInfo hf C W A front input N H
  have O := (sourceInfo hf C W A front input N (H.first input L)).value
  unfold trial
  apply V19BootProofBind.bind input L H Q
  exact dispatch A (o := fun i => (S i).value ((h i).take (l i))) input N O (H.rest input L)

end
end OwfCommit.V19BootProofLaunch
