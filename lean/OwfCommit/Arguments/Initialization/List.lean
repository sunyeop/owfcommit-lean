import OwfCommit.Arguments.Initialization.Exchange
import OwfCommit.Arguments.Initialization.Table
import OwfCommit.Arguments.Initialization.Bind

/-! Stack program for any ordered list of edges, including a partial
preloaded table and an arbitrary continuation. -/
namespace OwfCommit.ProverInitializationList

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

open ProverInitializationCapacity (ceiling budget charge envelope)
open ProverInitializationPacket (splitInfo noneInfo)
open ProverInitializationEdges (edges edge one store)
open ProverInitializationStore (edge_count)
open ProverInitializationTable (oneCost)
open ProverInitializationRounds (rounds)

variable {es : ∀ i, List (Edge (G i).vertices)}

theorem storeValue {o : X → Option (Transcript × Word)}
    (input : Fits r u) (H : Computes r u (digits fun i => (G i).vertices))
    (J : Computes r u (digits fun i => (pos (e i)).val)) (T : Traces r u t)
    (O : Present r u (fun _ => record) o) :
    Present r u (fun _ => packRows) (fun i => store (G i) (e i) (t i) (o i)) := by
  apply ProverInitializationPacket.split input O
  · intro Y p v c eq V K
    have D := input.restrict p
    have U := ProverInitializationStore.update (e := fun i => e (p i)) (t := fun i => t (p i))
      D (H.restrict p) (J.restrict p) (T.restrict p) V
    apply (cat D (wrap D U) K).output
    intro i
    dsimp only
    rw [eq i]
    rfl
  · intro Y p eq
    apply (literal (input.restrict p) []).output
    intro i
    dsimp only
    rw [eq i]
    rfl

include hf C W in
theorem send (input : Fits r u) (pub : Public r u n x G j)
    (J : Computes r u (digits fun i => (pos (e i)).val)) (T : Traces r u t)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => packValue packRows) (fun i =>
      one A P (n i) (x i) (G i) (k i) (j i) (e i) (t i,c i)) h := by
  have L := number input 1
  have P₀ := ProverInitializationAccess.memoryWidth A.toHardware input pub.time
  have E := (HonestImplementationPrograms.build f C W input pub.time).recvCoins
  have coin := ProverInitializationAccess.tape input P₀ E H
  let z := fun i =>
    (ProverInitializationCoins.fair (width A.toHardware (n i)) (k i) ((P).receiverCoins (n i))).value ((h i).take 1)
  have Z := (ProverInitializationAccess.tape input P₀ E (H.first input L)).value
  have info := ProverInitializationExchange.compile hf C W A (z := z) (e := e) (t := t)
    input pub J T Z K (H.rest input L)
  unfold one
  apply ProverInitializationBind.bind input L H coin
  exact ⟨info.gates,storeValue (G := G) (e := e) (t := t) input pub.vertices J T info.value⟩

include hf C W in
theorem visit {i : X → ℕ} {o : ∀ a, Option (Commitments (G a).vertices × Word)}
    (input : Fits r u) (pub : Public r u n x G j) (L : Edges r u es)
    (J : Computes r u (digits i)) (lt : ∀ a, i a < (es a).length)
    (O : Present r u (fun _ => packRows) o) (H : Tape r u h) :
    Info r u (fun _ => packValue packRows)
      (fun a => Script.step (edge A P (n a) (x a) (G a) (k a) (j a) (es a)) (i a) (o a)) h := by
  let q := fun a => (⟨i a,lt a⟩ : Fin (es a).length)
  have E := ProverInitializationStore.edge (i := q) (es := es) input L J
  apply splitInfo input O
  · intro Y p v c eq V K
    simp only [eq,Script.step,Option.elim_some,edge,List.getElem?_eq_getElem (lt _)]
    exact send hf C W A (e := fun y => (es (p y)).get (q (p y))) (t := v)
      (input.restrict p) (pub.restrict p) (E.restrict p) V K (H.restrict p)
  · intro Y p eq
    simp only [eq,Script.step,Option.elim_none]
    exact noneInfo (input.restrict p)

include hf C W in
theorem compile (input : Fits r u) (pub : Public r u n x G j) (L : Edges r u es)
    (T : Traces r u t) (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => packValue packRows)
      (fun i => edges A P (n i) (x i) (G i) (k i) (j i) (es i) (t i) (c i)) h := by
  have N := pub.time
  have Z := (HonestImplementationPrograms.build f C W input N).total
  have O := edge_count (es := es) input L
  apply Clocked.read (m := fun i => 1+(P).rounds (n i)) (a := fun i => (es i).length)
    (e := fun _ => packValue packRows)
    (f := fun i => Script.step (edge A P (n i) (x i) (G i) (k i) (j i) (es i)))
    (z := fun i => some (t i,c i)) _ input H
  refine ⟨plus input (number input 1) Z,O,cat input (wrap input T) K,?_,?_⟩
  · have B := size input N
    have Q := size input O
    have D := (const r 1).add ((size input Z).mul
      ((ProverInitializationCapacity.charge_poly C W A.toHardware).compose (a := n) B))
    have P₁ := (fits_of_computes T input).add (Q.mul (((const _ 2).mul D).add (const _ 2)))
    have P₂ := (fits_of_computes K input).add (Q.mul (B.fuel (guarded A.observer)))
    refine ⟨_,ProverInitializationCapacity.envelope_poly P₁ P₂,?_⟩
    intro i a ha w
    exact ProverInitializationTable.encoded (I := I) (f := f) A (n i) (x i) (G i) (k i) (j i)
      (es i) (t i) (c i) w a ha.le
  · intro Y p v i o w D U J lt R S
    exact visit hf C W A (i := i) (es := fun a => es (p a)) D ((pub.restrict p).rebase U)
      (U.seq (L.restrict p)) J lt R S

end
end OwfCommit.ProverInitializationList
