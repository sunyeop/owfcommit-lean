import OwfCommit.Arguments.Initialization.Frame

/-! Locate the selected edge, replay its predecessor transcript and serialize
the remaining edge order for the next call. -/
namespace OwfCommit.ProverInitializationPartial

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
open ProverInitializationEdges (edges)
open VerifierQueryBinary (count)
open ProverInitializationFrame (cut store)

variable {v : X → ℕ}

include hf C W in
theorem replay {es : ∀ i, List (Edge (G i).vertices)} (input : Fits r u)
    (pub : Public r u n x G j) (V : Computes r u (digits v))
    (E : Computes r u (digits fun i => (pos (e i)).val)) (L : Edges r u es)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => (edges A P (n i) (x i) (G i) (k i) (j i) (es i) (fun _ => []) (c i)).map
        (Option.map (ProverInitializationPrefix.frame (x i) (v i) (j i) (G i) (e i)))) h := by
  have T := ProverInitializationStore.empty input pub.vertices
  have result := ProverInitializationList.compile hf C W A (es := es) (t := fun _ _ => [])
    input pub L T K H
  exact ⟨result.gates,store A (e := e) (o := fun i =>
    (edges A P (n i) (x i) (G i) (k i) (j i) (es i) (fun _ => []) (c i)).value (h i))
    input pub V E result.value⟩

include hf C W in
theorem found (input : Fits r u) (pub : Public r u n x G j)
    (V : Computes r u (digits v)) (E : Computes r u (digits fun i => (pos (e i)).val))
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i =>
        let es := (edgeOrder (G i).vertices).take (v i)
        ((edges A P (n i) (x i) (G i) (k i) (j i) es (fun _ => []) (c i)).map
          (Option.map (ProverInitializationPrefix.frame (x i) (v i) (j i) (G i) (e i)))).limit
            (es.length * (1+(P).rounds (n i)))) h := by
  let es := fun i => (edgeOrder (G i).vertices).take (v i)
  have L := cut (es := fun i => edgeOrder (G i).vertices) input
    (ProverInitializationCheck.order input pub.vertices) V
  have M := times input (edge_count (es := es) input L)
    (plus input (number input 1) (HonestImplementationPrograms.build f C W input pub.time).total)
  exact ProverInitializationBind.limit input M H
    (replay hf C W A (e := e) (es := es) input pub V E L K H)
    (replay hf C W A (e := e) (es := es) input pub V E L K (H.first input M))

include hf C W in
theorem compile (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v)) (J : Computes r u (digits j))
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => partialRow red A P (n i) (k i) (x i) (v i) (j i) (c i)) h := by
  let Y := fun i => (red).target (n i) (x i)
  obtain ⟨D,T⟩ := ArgumentImplementationDirected.target front input N B
  have pub : Public r u n x Y j := ⟨N,B,D,T,J⟩
  apply ProverInitializationBind.byTest input (natLt input V (count input D))
  · intro Z p eq
    have lt (i) : v (p i) < (edgeOrder (Y (p i)).vertices).length := of_decide_eq_true (eq i)
    let q := fun i => (⟨v (p i),lt i⟩ : Fin (edgeOrder (Y (p i)).vertices).length)
    let a := fun i => (edgeOrder (Y (p i)).vertices).get (q i)
    have E := (V.restrict p).output (w := digits fun i => (pos (a i)).val)
      (by intro i; simp only [digits,a,GraphAccessBasic.pos_edge,q])
    have get (i) : (edgeOrder ((red).target (n (p i)) (x (p i))).vertices)[v (p i)]? = some (a i) :=
      List.getElem?_eq_getElem (lt i)
    simp only [partialRow,get]
    exact found hf C W A (e := a) (input.restrict p) (pub.restrict p) (V.restrict p)
      E (K.restrict p) (H.restrict p)
  · intro Z p eq
    have ge (i) : (edgeOrder (Y (p i)).vertices).length ≤ v (p i) :=
      Nat.le_of_not_gt (of_decide_eq_false (eq i))
    have get (i) : (edgeOrder ((red).target (n (p i)) (x (p i))).vertices)[v (p i)]? = none :=
      List.getElem?_eq_none (ge i)
    simp only [partialRow,get]
    exact ⟨literal (input.restrict p) [false],literal (input.restrict p) []⟩

end
end OwfCommit.ProverInitializationPartial
