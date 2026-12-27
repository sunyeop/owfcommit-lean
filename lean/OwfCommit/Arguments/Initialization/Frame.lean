import OwfCommit.Arguments.Initialization.List
import OwfCommit.Arguments.Initialization.Allocation
import OwfCommit.Arguments.Initialization.Check
import OwfCommit.Arguments.Implementation.Directed

/-! Construct the selected edge and its saved suffix, including the encoded
commitment table but excluding every quantum register. -/
namespace OwfCommit.ProverInitializationFrame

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

open ProverInitializationStore (edge_count)
open VerifierQueryBinary (numberField count)
open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.OpeningLiveSend.edgeList from OwfCommit.Opening.OpeningLiveSend

variable {v g : X → ℕ} {es : ∀ i, List (Edge (g i))}

theorem cut (input : Fits r u) (E : Edges r u es) (V : Computes r u (digits v)) :
    Edges r u (fun i => (es i).take (v i)) := by
  apply (WordAlgorithmList.prefixPart (e := fun _ => ones) (l := fun i => whereAt (es i))
    input E V).output
  intro i
  simp only [whereAt,List.map_take]

theorem skip (input : Fits r u) (E : Edges r u es) (V : Computes r u (digits v)) :
    Edges r u (fun i => (es i).drop (v i)) := by
  apply (WordAlgorithmSequence.tail (e := fun _ => ones) (l := fun i => whereAt (es i))
    input E V).output
  intro i
  simp only [whereAt,List.map_drop]

theorem suffix (input : Fits r u) (H : Computes r u (digits g)) (E : Edges r u es) :
    Computes r u (fun i => NPRowCodec.encodeNat (es i).length ++
      OwfCommit.OpeningLiveSend.edgeList (es i)) := by
  let m := fun i => (es i).length
  let p := fun i : Range m => i.1
  have L := edge_count (es := es) input E
  have V := room input L
  have U := WordAlgorithmPair.tail V
  have I := ProverInitializationStore.edge (es := fun i => es (p i)) (i := fun i => i.2)
    V (U.seq (E.restrict p)) (GateArithmeticTable.index input L)
  have B := ProverInitializationRow.edge (e := fun i => (es (p i)).get i.2) V (U.seq (H.restrict p)) I
  have T := WordAlgorithmTable.table (f := fun i j =>
    OwfCommit.SharedOpeningProgram.Query.edgeWord ((es i).get j)) input L B
  apply (cat input (numberField input L) T).output
  intro i
  congr 1
  rw [← WordAlgorithmGather.flat (v := fun j =>
    OwfCommit.SharedOpeningProgram.Query.edgeWord ((es i).get j))]
  exact WordAlgorithmList.located _ _


theorem saved (input : Fits r u) (pub : Public r u n x G j)
    (V : Computes r u (digits v)) (E : Computes r u (digits fun i => (pos (e i)).val))
    (T : Traces r u t) (K : Computes r u c) :
    Computes r u (fun i => encode (n i) (memory A.toHardware (n i))
      (ProverInitializationPrefix.frame (x i) (v i) (j i) (G i) (e i) (t i,c i))) := by
  have W := ProverInitializationAccess.memoryWidth A.toHardware input pub.time
  have Q := ProverInitializationRow.send (t := t) (e := e) (s := fun _ => []) input pub W T K E
    (WordAlgorithmHistory.empty input)
  have O := ProverInitializationCheck.order input pub.vertices
  have S := skip (es := fun i => edgeOrder (G i).vertices) input O (plus input V (number input 1))
  exact cat input Q (suffix (es := fun i => (edgeOrder (G i).vertices).drop (v i + 1))
    input pub.vertices S)

theorem store {o : ∀ i, Option (Commitments (G i).vertices × Word)}
    (input : Fits r u) (pub : Public r u n x G j)
    (V : Computes r u (digits v)) (E : Computes r u (digits fun i => (pos (e i)).val))
    (O : Present r u (fun _ => packRows) o) :
    Found r u (fun i => encode (n i) (memory A.toHardware (n i)))
      (fun i => (o i).map (ProverInitializationPrefix.frame (x i) (v i) (j i) (G i) (e i))) := by
  apply ProverInitializationPacket.split input O
  · intro Y p t c eq T K
    simp only [eq,Option.map_some]
    have D := input.restrict p
    exact cat D (literal D [true]) (saved A (t := t) (e := fun i => e (p i))
      D (pub.restrict p) (V.restrict p) (E.restrict p) T K)
  · intro Y p eq
    simp only [eq,Option.map_none]
    exact literal (input.restrict p) []

end
end OwfCommit.ProverInitializationFrame
