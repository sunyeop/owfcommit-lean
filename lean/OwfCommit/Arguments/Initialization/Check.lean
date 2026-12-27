import OwfCommit.Arguments.Initialization.List
import OwfCommit.Arguments.Initialization.Round
import OwfCommit.Arguments.GraphAccess.Wire

/-! Generate every request and every saved graph control through the
verifier's answer check. The supplied message may be malformed. -/
namespace OwfCommit.ProverInitializationCheck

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

open ProverInitializationRound (round answer filter stride all duration rounds)
open ProverInitializationPacket (splitInfo)
open WordAlgorithmFind (tag Found)
open ProverInitializationChannel (channel)
open VerifierQueryBinary (count)
open VerifierInputReport (save)

variable {b : X → Bool}

include hf C W in
theorem decision {o : X → Option (Word × Word)} (input : Fits r u)
    (pub : Public r u n x G j) (T : Traces r u t) (B : Bit r u b)
    (O : Computes r u (fun i => save (o i))) :
    Found r u (fun _ => id) (fun i => filter P (n i) (G i) (b i) (t i) (o i)) := by
  apply ProverInitializationPacket.split input (ProverInitializationPacket.saved O)
  · intro Y p m c eq M K
    have D := input.restrict p
    have R := GraphAccessWire.verifier (G := fun i => G (p i)) (t := fun i => t (p i))
      hf C W D (pub.time.restrict p) (pub.vertices.restrict p) (pub.graph.restrict p)
      (T.restrict p) (B.restrict p) M
    apply (byBit D R (cat D (literal D [true]) K) (literal D [])).output
    intro i
    simp only [eq,filter,Option.bind_some,id]
    split <;> rfl
  · intro Y p eq
    apply (literal (input.restrict p) []).output
    intro i
    dsimp only
    rw [eq i]
    rfl

include hf C W in
theorem issue (input : Fits r u) (pub : Public r u n x G j)
    (T : Traces r u t) (B : Bit r u b) (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => tag id) (fun i =>
      answer A P (n i) (x i) (G i) (k i) (j i) (b i) (t i,c i)) h := by
  let q := fun i => Query.answer (n i)
    ⟨x i,G i,j i,t i,c i,memory A.toHardware (n i)⟩ (b i)
  have Q : Computes r u (fun i => (q i).encode) := ProverInitializationRow.answer (t := t)
    input pub (ProverInitializationAccess.memoryWidth A.toHardware input pub.time) T K B
  have I := ProverInitializationAccess.send (q := q) A.toHardware input pub.time Q H
  exact ⟨I.gates,decision hf C W (t := t) input pub T B I.value⟩

theorem order {g : X → ℕ} (input : Fits r u) (H : Computes r u (digits g)) :
    Edges r u (fun i => edgeOrder (g i)) := by
  have L := count input H
  have T := WordAlgorithmData.vector (e := fun _ => ones)
    (b := fun i (a : Fin (entries (g i))) => a.val) input L (GateArithmeticTable.index input L)
  apply T.output
  intro i
  have eq (m : ℕ) : whereAt (edgeOrder m) = List.ofFn (fun a : Fin (entries m) => a.val) := by
    have h := congrArg (@whereAt m) (List.ofFn_get (edgeOrder m))
    rw [← h,whereAt,List.map_ofFn]
    simp only [Function.comp_def,GraphAccessBasic.pos_edge]
  exact congrArg (serial ones) (eq (g i)).symm

include C W in
theorem size (input : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits fun i => (G i).vertices)) :
    Computes r u (digits fun i => stride P (n i) (G i).vertices) :=
  times input (count input H) (plus input (number input 1) (HonestImplementationPrograms.build f C W input N).total)

include C W in
theorem time (input : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits fun i => (G i).vertices)) :
    Computes r u (digits fun i => duration P (n i) (G i).vertices) :=
  plus input (number input 1) (plus input (size (G := G) (f := f) C W input N H) (number input 1))

include hf C W in
theorem respond {o : ∀ i, Option (Commitments (G i).vertices × Word)}
    (input : Fits r u) (pub : Public r u n x G j) (B : Bit r u b)
    (O : Present r u (fun _ => packRows) o) (H : Tape r u h) :
    Info r u (fun _ => tag id)
      (fun i => (o i).elim (Script.pure none) (answer A P (n i) (x i) (G i) (k i) (j i) (b i))) h := by
  apply splitInfo input O
  · intro Y p v c eq V K
    simp only [eq,Option.elim_some]
    exact issue hf C W A (t := v) (input.restrict p) (pub.restrict p) V (B.restrict p) K (H.restrict p)
  · intro Y p eq
    simp only [eq,Option.elim_none]
    exact ⟨literal (input.restrict p) [false],literal (input.restrict p) []⟩

include hf C W in
theorem allInfo (input : Fits r u) (pub : Public r u n x G j)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => packValue packRows)
      (fun i => all A P (n i) (x i) (G i) (k i) (j i) (c i)) h :=
  ProverInitializationList.compile hf C W A (es := fun i => edgeOrder (G i).vertices)
    (t := fun _ _ => []) input pub (order input pub.vertices)
    (ProverInitializationStore.empty input pub.vertices) K H

include hf C W in
theorem body (input : Fits r u) (pub : Public r u n x G j)
    (K : Computes r u c) (B : Bit r u b) (H : Tape r u h) :
    Info r u (fun _ => tag id)
      (fun i => (all A P (n i) (x i) (G i) (k i) (j i) (c i)).live
        (stride P (n i) (G i).vertices)
        (answer A P (n i) (x i) (G i) (k i) (j i) (b i))) h := by
  let S := fun i => all A P (n i) (x i) (G i) (k i) (j i) (c i)
  let l := fun i => stride P (n i) (G i).vertices
  have L := size (G := G) (f := f) C W input pub.time pub.vertices
  have info := allInfo hf C W A input pub K H
  have T := (allInfo hf C W A input pub K (H.first input L)).value
  apply ProverInitializationBind.bind input L H info
  exact respond hf C W A (o := fun i => (S i).value ((h i).take (l i))) input pub B T (H.rest input L)

include hf C W in
theorem compile (input : Fits r u) (pub : Public r u n x G j)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => tag id)
      (fun i => round A P (n i) (x i) (G i) (k i) (j i) (c i)) h := by
  have L := number input 1
  have Q := ProverInitializationAccess.memoryWidth A.toHardware input pub.time
  have E := ProverInitializationAccess.challenge input Q H
  have B := (ProverInitializationAccess.challenge input Q (H.first input L)).value
  unfold ProverInitializationRound.round
  apply ProverInitializationBind.bind input L H E
  exact body hf C W A input pub K B (H.rest input L)

end
end OwfCommit.ProverInitializationCheck
