import V19BootProofList
import V19BootProofAllocation
import V19BootProofCheck
import V19BridgeProofDirected

/-! Construct the selected edge and its saved suffix, including the encoded
commitment table but excluding every quantum register. -/
namespace OwfCommit.V19BootProofFrame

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

open V19BootProofStore (edge_count)
open V19QueryProofBinary (numberField count)
open private OwfCommit.V19SharedOpeningProgram.Query.edgeWord from V19SharedOpeningProgram
open private OwfCommit.V19OpeningLiveSend.edgeList from V19OpeningLiveSend

variable {v g : X → ℕ} {es : ∀ i, List (Edge (g i))}

theorem cut (input : Fits r u) (E : Edges r u es) (V : Computes r u (digits v)) :
    Edges r u (fun i => (es i).take (v i)) := by
  apply (V19RoutineProofList.prefixPart (e := fun _ => ones) (l := fun i => whereAt (es i))
    input E V).output
  intro i
  simp only [whereAt,List.map_take]

theorem skip (input : Fits r u) (E : Edges r u es) (V : Computes r u (digits v)) :
    Edges r u (fun i => (es i).drop (v i)) := by
  apply (V19RoutineProofSequence.tail (e := fun _ => ones) (l := fun i => whereAt (es i))
    input E V).output
  intro i
  simp only [whereAt,List.map_drop]

theorem suffix (input : Fits r u) (H : Computes r u (digits g)) (E : Edges r u es) :
    Computes r u (fun i => V19NPRowCodec.encodeNat (es i).length ++
      OwfCommit.V19OpeningLiveSend.edgeList (es i)) := by
  let m := fun i => (es i).length
  let p := fun i : Range m => i.1
  have L := edge_count (es := es) input E
  have V := room input L
  have U := V19RoutineProofPair.tail V
  have I := V19BootProofStore.edge (es := fun i => es (p i)) (i := fun i => i.2)
    V (U.seq (E.restrict p)) (V19CircuitProofTable.index input L)
  have B := V19BootProofRow.edge (e := fun i => (es (p i)).get i.2) V (U.seq (H.restrict p)) I
  have T := V19RoutineProofTable.table (f := fun i j =>
    OwfCommit.V19SharedOpeningProgram.Query.edgeWord ((es i).get j)) input L B
  apply (cat input (numberField input L) T).output
  intro i
  congr 1
  rw [← V19RoutineProofGather.flat (v := fun j =>
    OwfCommit.V19SharedOpeningProgram.Query.edgeWord ((es i).get j))]
  exact V19RoutineProofList.located _ _


theorem saved (input : Fits r u) (pub : Public r u n x G j)
    (V : Computes r u (digits v)) (E : Computes r u (digits fun i => (pos (e i)).val))
    (T : Traces r u t) (K : Computes r u c) :
    Computes r u (fun i => encode (n i) (memory A.toHardware (n i))
      (V19BootProofPrefix.frame (x i) (v i) (j i) (G i) (e i) (t i,c i))) := by
  have W := V19BootProofAccess.memoryWidth A.toHardware input pub.time
  have Q := V19BootProofRow.send (t := t) (e := e) (s := fun _ => []) input pub W T K E
    (V19RoutineProofHistory.empty input)
  have O := V19BootProofCheck.order input pub.vertices
  have S := skip (es := fun i => edgeOrder (G i).vertices) input O (plus input V (number input 1))
  exact cat input Q (suffix (es := fun i => (edgeOrder (G i).vertices).drop (v i + 1))
    input pub.vertices S)

theorem store {o : ∀ i, Option (Commitments (G i).vertices × Word)}
    (input : Fits r u) (pub : Public r u n x G j)
    (V : Computes r u (digits v)) (E : Computes r u (digits fun i => (pos (e i)).val))
    (O : Present r u (fun _ => packRows) o) :
    Found r u (fun i => encode (n i) (memory A.toHardware (n i)))
      (fun i => (o i).map (V19BootProofPrefix.frame (x i) (v i) (j i) (G i) (e i))) := by
  apply V19BootProofPacket.split input O
  · intro Y p t c eq T K
    simp only [eq,Option.map_some]
    have D := input.restrict p
    exact cat D (literal D [true]) (saved A (t := t) (e := fun i => e (p i))
      D (pub.restrict p) (V.restrict p) (E.restrict p) T K)
  · intro Y p eq
    simp only [eq,Option.map_none]
    exact literal (input.restrict p) []

end
end OwfCommit.V19BootProofFrame
