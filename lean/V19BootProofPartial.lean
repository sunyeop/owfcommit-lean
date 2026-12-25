import V19BootProofFrame

/-! Locate the selected edge, replay its predecessor transcript and serialize
the remaining edge order for the next call. -/
namespace OwfCommit.V19BootProofPartial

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
open V19BootProofEdges (edges)
open V19QueryProofBinary (count)
open V19BootProofFrame (cut store)

variable {v : X → ℕ}

include hf C W in
theorem replay {es : ∀ i, List (Edge (G i).vertices)} (input : Fits r u)
    (pub : Public r u n x G j) (V : Computes r u (digits v))
    (E : Computes r u (digits fun i => (pos (e i)).val)) (L : Edges r u es)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => (edges A P (n i) (x i) (G i) (k i) (j i) (es i) (fun _ => []) (c i)).map
        (Option.map (V19BootProofPrefix.frame (x i) (v i) (j i) (G i) (e i)))) h := by
  have T := V19BootProofStore.empty input pub.vertices
  have result := V19BootProofList.compile hf C W A (es := es) (t := fun _ _ => [])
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
          (Option.map (V19BootProofPrefix.frame (x i) (v i) (j i) (G i) (e i)))).limit
            (es.length * (1+(P).rounds (n i)))) h := by
  let es := fun i => (edgeOrder (G i).vertices).take (v i)
  have L := cut (es := fun i => edgeOrder (G i).vertices) input
    (V19BootProofCheck.order input pub.vertices) V
  have M := times input (edge_count (es := es) input L)
    (plus input (number input 1) (V19HonestProofPrograms.build f C W input pub.time).total)
  exact V19BootProofBind.limit input M H
    (replay hf C W A (e := e) (es := es) input pub V E L K H)
    (replay hf C W A (e := e) (es := es) input pub V E L K (H.first input M))

include hf C W in
theorem compile (input : Fits r u) (N : Computes r u (digits n))
    (B : Computes r u x) (V : Computes r u (digits v)) (J : Computes r u (digits j))
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun i => tag (encode (n i) (memory A.toHardware (n i))))
      (fun i => partialRow red A P (n i) (k i) (x i) (v i) (j i) (c i)) h := by
  let Y := fun i => (red).target (n i) (x i)
  obtain ⟨D,T⟩ := V19BridgeProofDirected.target front input N B
  have pub : Public r u n x Y j := ⟨N,B,D,T,J⟩
  apply V19BootProofBind.byTest input (natLt input V (count input D))
  · intro Z p eq
    have lt (i) : v (p i) < (edgeOrder (Y (p i)).vertices).length := of_decide_eq_true (eq i)
    let q := fun i => (⟨v (p i),lt i⟩ : Fin (edgeOrder (Y (p i)).vertices).length)
    let a := fun i => (edgeOrder (Y (p i)).vertices).get (q i)
    have E := (V.restrict p).output (w := digits fun i => (pos (a i)).val)
      (by intro i; simp only [digits,a,V19GuardProofBasic.pos_edge,q])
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
end OwfCommit.V19BootProofPartial
