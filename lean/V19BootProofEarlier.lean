import V19BootProofPartial
import V19BootProofReplay

/-! Compute the initial classical control and the earlier accepted rows. -/
namespace OwfCommit.V19BootProofEarlier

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


open V19QueryProofBinary (numberField)
open V19DecodeProofField (unary)
open V19BootProofRound (rounds)
open V19BootProofCoins (fair)
open private OwfCommit.V19NPRowCodec.bitWord from V19NPRowCodec
open private OwfCommit.GraphWire.edgeVector from GraphWire
variable {v : X → ℕ}

theorem initial (input : Fits r u) (pub : Public r u n x G j) :
    Computes r u (fun i => (uniformFamily R).start A (n i) (x i) (G i)) := by
  have F := cat input (cat input (cat input (wrap input pub.statement) (numberField input pub.vertices))
    (literal input (V19NPRowCodec.encodeNat 0))) (literal input (V19NPRowCodec.encodeNat 0))
  have V := pub.graph.output (w := fun i => GraphWire.encodeVector OwfCommit.V19NPRowCodec.bitWord
    (OwfCommit.GraphWire.edgeVector (G i).graph)) (fun i => (V19BootProofRow.bitVector (G i)).symm)
  have T := V19BootProofRow.traces (t := fun _ _ => []) input pub.vertices
    (V19BootProofStore.empty input pub.vertices)
  have D := cat input (cat input (cat input F V) T) (literal input (frame []))
  have Q : Computes r u (fun i => true :: (Query.start (n i)
      ⟨x i,G i,0,fun _ => [],[],0⟩).encode) :=
    cat input (literal input [true,false,true]) (cat input (unary input pub.time) D)
  exact V19DecodeProofReport.observed input (guarded A.observer) Q pub.time

include hf C W in
theorem allowed {o : X → Option Word} (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v)) (J : Computes r u (digits j))
    (O : Found r u (fun _ => id) o) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => (o i).elim (Script.pure none)
        (partialRow red A P (n i) (k i) (x i) (v i) (j i))) h := by
  apply V19BootProofBind.casesInfo (o := o) input (present input O)
  · intro Y p c eq
    have D := input.restrict p
    have K := recover (o := fun i => o (p i)) D (O.restrict p) eq
    simp only [eq,Option.elim_some]
    exact V19BootProofPartial.compile hf C W A front D (N.restrict p) (B.restrict p)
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
  obtain ⟨D,T⟩ := V19BridgeProofDirected.target front input N B
  have pub : Public r u n x Y j := ⟨N,B,D,T,J⟩
  let S := fun i => rounds A P (n i) (x i) (Y i) (k i)
    ((uniformFamily R).start A (n i) (x i) (Y i)) (j i)
  let l := fun i => j i * duration P (n i) (Y i).vertices
  have L := times input J (V19BootProofCheck.time (G := Y) (f := f) C W input N D)
  have K := initial A input pub
  have I := V19BootProofReplay.compile hf C W A input pub K H
  have O := (V19BootProofReplay.compile hf C W A input pub K (H.first input L)).value
  unfold before
  apply V19BootProofBind.bind input L H I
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
  have D := (V19BridgeProofDirected.target front input N B).1
  have T := V19BootProofCheck.time (G := G) (f := f) C W input N D
  have S := V19BootProofCheck.size (G := G) (f := f) C W input N D
  apply V19BootProofBind.casesInfo (o := o) input (present input O)
  · intro Y p j eq
    have E := input.restrict p
    have J : Computes (fun i => r (p i)) (fun i => u (p i)) (digits j) :=
      recover (o := fun i => o (p i)) E (O.restrict p) eq
    have L := plus E (times E J (T.restrict p)) (S.restrict p)
    have F := H.restrict p
    simp only [eq,Option.elim_some]
    exact V19BootProofBind.limit E L F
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
  have Q := V19BootProofAccess.memoryWidth A.toHardware input N
  have R := V19BridgeProofCount.rounds input N
  have first := V19BootProofAccess.tape input Q R H
  let b := fun i => (fair (width A.toHardware (n i)) (k i) (logSquaredRounds (n i))).value
    ((h i).take 1)
  have T := (V19BootProofAccess.tape input Q R (H.first input L)).value
  have O := V19BridgeProofCount.countdown (tape := b) input T
  unfold prior
  apply V19BootProofBind.bind input L H first
  exact counted hf C W A front (o := fun i => decode _ (b i)) input N B V O (H.rest input L)

end
end OwfCommit.V19BootProofEarlier
