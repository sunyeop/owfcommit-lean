import OwfCommit.Arguments.Initialization.Partial
import OwfCommit.Arguments.Initialization.Replay

/-! Compute the initial classical control and the earlier accepted rows. -/
namespace OwfCommit.ProverInitializationEarlier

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


open VerifierQueryBinary (numberField)
open VerifierInputField (unary)
open ProverInitializationRound (rounds)
open ProverInitializationCoins (fair)
open private OwfCommit.NPRowCodec.bitWord from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
variable {v : X → ℕ}

theorem initial (input : Fits r u) (pub : Public r u n x G j) :
    Computes r u (fun i => (uniformFamily R).start A (n i) (x i) (G i)) := by
  have F := cat input (cat input (cat input (wrap input pub.statement) (numberField input pub.vertices))
    (literal input (NPRowCodec.encodeNat 0))) (literal input (NPRowCodec.encodeNat 0))
  have V := pub.graph.output (w := fun i => GraphWire.encodeVector OwfCommit.NPRowCodec.bitWord
    (OwfCommit.GraphWire.edgeVector (G i).graph)) (fun i => (ProverInitializationRow.bitVector (G i)).symm)
  have T := ProverInitializationRow.traces (t := fun _ _ => []) input pub.vertices
    (ProverInitializationStore.empty input pub.vertices)
  have D := cat input (cat input (cat input F V) T) (literal input (frame []))
  have Q : Computes r u (fun i => true :: (Query.start (n i)
      ⟨x i,G i,0,fun _ => [],[],0⟩).encode) :=
    cat input (literal input [true,false,true]) (cat input (unary input pub.time) D)
  exact VerifierInputReport.observed input (guarded A.observer) Q pub.time

include hf C W in
theorem allowed {o : X → Option Word} (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v)) (J : Computes r u (digits j))
    (O : Found r u (fun _ => id) o) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => (o i).elim (Script.pure none)
        (partialRow red A P (n i) (k i) (x i) (v i) (j i))) h := by
  apply ProverInitializationBind.casesInfo (o := o) input (present input O)
  · intro Y p c eq
    have D := input.restrict p
    have K := recover (o := fun i => o (p i)) D (O.restrict p) eq
    simp only [eq,Option.elim_some]
    exact ProverInitializationPartial.compile hf C W A front D (N.restrict p) (B.restrict p)
      (V.restrict p) (J.restrict p) K (H.restrict p)
  · intro Y p eq
    simp only [eq,Option.elim_none]
    exact ⟨literal (input.restrict p) [false],literal (input.restrict p) []⟩

include hf C W in
theorem previous (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v)) (J : Computes r u (digits j))
    (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => before red A P (n i) (k i) (x i) (v i) (j i)) h := by
  let Y := fun i => (red).target (n i) (x i)
  obtain ⟨D,T⟩ := ArgumentImplementationDirected.target front input N B
  have pub : Public r u n x Y j := ⟨N,B,D,T,J⟩
  let S := fun i => rounds A P (n i) (x i) (Y i) (k i)
    ((uniformFamily R).start A (n i) (x i) (Y i)) (j i)
  let l := fun i => j i * duration P (n i) (Y i).vertices
  have L := times input J (ProverInitializationCheck.time (G := Y) (f := f) C W input N D)
  have K := initial A input pub
  have I := ProverInitializationReplay.compile hf C W A input pub K H
  have O := (ProverInitializationReplay.compile hf C W A input pub K (H.first input L)).value
  unfold before
  apply ProverInitializationBind.bind input L H I
  exact allowed hf C W A front (o := fun i => (S i).value ((h i).take (l i)))
    input N B V J O (H.rest input L)

include hf C W in
theorem counted {o : X → Option ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v))
    (O : Found r u (fun _ => ones) o) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => (o i).elim (Script.pure none) (fun a =>
        (before red A P (n i) (k i) (x i) (v i) a).limit
          (span P (n i) a ((red).target (n i) (x i)).vertices))) h := by
  let G := fun i => (red).target (n i) (x i)
  have D := (ArgumentImplementationDirected.target front input N B).1
  have T := ProverInitializationCheck.time (G := G) (f := f) C W input N D
  have S := ProverInitializationCheck.size (G := G) (f := f) C W input N D
  apply ProverInitializationBind.casesInfo (o := o) input (present input O)
  · intro Y p j eq
    have E := input.restrict p
    have J : Computes (fun i => r (p i)) (fun i => u (p i)) (digits j) :=
      recover (o := fun i => o (p i)) E (O.restrict p) eq
    have L := plus E (times E J (T.restrict p)) (S.restrict p)
    have F := H.restrict p
    simp only [eq,Option.elim_some]
    exact ProverInitializationBind.limit E L F
      (previous hf C W A front E (N.restrict p) (B.restrict p) (V.restrict p) J F)
      (previous hf C W A front E (N.restrict p) (B.restrict p) (V.restrict p) J (F.first E L))
  · intro Y p eq
    simp only [eq,Option.elim_none]
    exact ⟨literal (input.restrict p) [false],literal (input.restrict p) []⟩

include hf C W in
theorem compile (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v)) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => prior red A P (n i) (k i) (x i) (v i)) h := by
  have L := number input 1
  have Q := ProverInitializationAccess.memoryWidth A.toHardware input N
  have R := ArgumentImplementationCount.rounds input N
  have first := ProverInitializationAccess.tape input Q R H
  let b := fun i => (fair (width A.toHardware (n i)) (k i) (logSquaredRounds (n i))).value
    ((h i).take 1)
  have T := (ProverInitializationAccess.tape input Q R (H.first input L)).value
  have O := ArgumentImplementationCount.countdown (tape := b) input T
  unfold prior
  apply ProverInitializationBind.bind input L H first
  exact counted hf C W A front (o := fun i => decode _ (b i)) input N B V O (H.rest input L)

end
end OwfCommit.ProverInitializationEarlier
