import OwfCommit.Arguments.Initialization.Earlier
import OwfCommit.Arguments.Initialization.Send
import OwfCommit.Arguments.Implementation.Zero

/-! Uniform generation of the source, including both independent
selections, and the observed report on the first external message. -/
namespace OwfCommit.ProverInitializationLaunch

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false


open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open ProverInitializationRow (Public vector table packRows Edges whereAt)
open ProverInitializationTape (Tape)
open ProverInitializationPacket (packValue Present)
open ProverInitializationRepeat (Clocked Info)
open GraphAccessBasic (Traces pos edge_pos)
open VerifierInputReport (save)
attribute [local irreducible] ProtocolGrid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => PublicTheorem.protocol I.wire f


variable {X : Type} {r k n j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {e : ∀ i, Edge (G i).vertices} {t : ∀ i, Commitments (G i).vertices}
    {s : X → Transcript} {h : ∀ i, History (k i)}
    {z : ∀ i, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n i))}


open OpeningLiveSend (encode graphQuery)
open NPStreamSource (Frame)
open WordAlgorithmFind (tag Found present recover)
open ProverInitializationAllocation (slotWidth prefixSteps rowSteps)
open ProverInitializationPrefix (span before partialRow prior)
open ProverInitializationRound (duration stride)
open SharedOpeningProgram (uniformFamily uniformGenerators uniformGenerator_polynomial)
open SequentialSoundness (logSquaredRounds)
open NPOnlineSchedule (decode)
open UniformDirectedCompiler (Compiler)

variable (front : Compiler R)
local notation "red" => front.toBinary.toReduction


open ProverInitializationSend (Reply response external trial)
open ProverInitializationCoins (fair)
open ProverInitializationChannel (channel start)
open ArgumentImplementationObserve (packet packetEncoding)
open SharedOpening (reportFrame decodeReport)

def write : Reply → Word
  | none => []
  | some (m,c) => true :: reportFrame m c

@[simp] theorem decode_write (o : Reply) : decodeReport (write o) = o := by
  rcases o with _|⟨m,c⟩
  · rfl
  · exact SharedOpening.decodeReport_frame m c

theorem packet_write (n d : ℕ) (s : Frame Word) (o : Reply) :
    packet n d s o = write (response n d s o) := by
  rcases o with _ | ⟨m,c⟩ <;> rfl

theorem emit {b : X → Frame Word} (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u (fun i => encode (n i) (memory A.toHardware (n i)) (b i))) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => external A (n i) (k i) (b i)) h := by
  let q := fun i => graphQuery (n i) (memory A.toHardware (n i)) (b i) []
  let o := fun i => (channel A.toHardware (n i) (k i) (q i)).value (h i)
  have R := ArgumentImplementationQuery.separate input V
  have Q := ArgumentImplementationQuery.Parts.invoke (t := fun _ => []) input R
    (literal input (NPRowCodec.encodeTranscript []))
  have D := ProverInitializationAccess.send A.toHardware (q := q) input N Q H
  exact ⟨D.gates,(packetEncoding (o := o) input R D.value).output (fun _ => packet_write ..)⟩

theorem dispatch {o : X → Option (Frame Word)} (input : Fits r u) (N : Computes r u (digits n))
    (O : Found r u (fun i => encode (n i) (memory A.toHardware (n i))) o) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i =>
      (o i).elim (Script.pure none) (external A (n i) (k i))) h := by
  apply ProverInitializationBind.casesInfo (o := o) input (present input O)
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
      (fun i => ProverInitializationAllocation.source red A P (n i) (k i)) h := by
  let L := number input 1
  have Q := ProverInitializationAccess.memoryWidth A.toHardware input N
  have E := ArgumentImplementationCount.coinCount red A input N
  have T := ProverInitializationAccess.tape input Q E H
  let cc := fun i => NPGenerator.coinCount (uniformFamily R) (@uniformGenerators R) red
    (@uniformGenerator_polynomial R) A (n i)
  let z := fun i => (fair (width A.toHardware (n i)) (k i) (cc i)).value ((h i).take 1)
  have V := ArgumentImplementationZero.slot red A (z := z) input N
    (ProverInitializationAccess.tape input Q E (H.first input L)).value
  have F := H.rest input L
  have U := ProverInitializationAccess.source A.toHardware input N F
  have B := (ProverInitializationAccess.source A.toHardware input N (F.first input L)).value
  unfold ProverInitializationAllocation.source
  apply ProverInitializationBind.bind input L H T
  apply ProverInitializationBind.bind input L F U
  exact ProverInitializationEarlier.compile hf C W A front input N B V (F.rest input L)

include C W in
theorem prefixClock (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => prefixSteps red A P (n i)) := by
  let b := (ProverInitializationAllocation.top red A).val
  have L := number input 1
  have Y := fuel input N b.1 b.2
  have Z := (HonestImplementationPrograms.build f C W input N).total
  have S := times input (power input Y 2) (plus input L Z)
  have T := ArgumentImplementationCount.rounds input N
  exact plus input (times input T (plus input L (plus input S L))) S

include C W in
theorem slot (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => slotWidth red A P (n i)) := by
  have Q := fuel input N A.gates.coefficient A.gates.degree
  have Y := (HonestImplementationPrograms.build f C W input N).recvCoins
  have T := ArgumentImplementationCount.rounds input N
  have V := ArgumentImplementationCount.coinCount red A input N
  exact plus input (plus input (plus input (plus input (number input 1) Q) Y) T) V

include C W in
theorem ticks (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => 1+(1+(1+prefixSteps red A P (n i)))) := by
  have L := number input 1
  exact plus input L (plus input L (plus input L (prefixClock (f := f) C W A front input N)))

include hf C W in
theorem compile (input : Fits r u) (N : Computes r u (digits n)) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => trial red A P (n i) (k i)) h := by
  let S := fun i => ProverInitializationAllocation.source red A P (n i) (k i)
  let l := fun i => 1+(1+(1+prefixSteps red A P (n i)))
  have L := ticks (f := f) C W A front input N
  have Q := sourceInfo hf C W A front input N H
  have O := (sourceInfo hf C W A front input N (H.first input L)).value
  unfold trial
  apply ProverInitializationBind.bind input L H Q
  exact dispatch A (o := fun i => (S i).value ((h i).take (l i))) input N O (H.rest input L)

end
end OwfCommit.ProverInitializationLaunch
