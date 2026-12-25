import V19BootProofList
import V19BootProofRound
import V19GuardProofWire

/-! Generate every request and every saved graph control through the
verifier's answer check. The supplied message may be malformed. -/
namespace OwfCommit.V19BootProofCheck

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

open V19BootProofRound (round answer filter stride all duration rounds)
open V19BootProofPacket (splitInfo)
open V19RoutineProofFind (tag Found)
open V19BootProofChannel (channel)
open V19QueryProofBinary (count)
open V19DecodeProofReport (save)

variable {b : X → Bool}

include hf C W in
theorem decision {o : X → Option (Word × Word)} (input : Fits r u)
    (pub : Public r u n x G j) (T : Traces r u t) (B : Bit r u b)
    (O : Computes r u (fun i => save (o i))) :
    Found r u (fun _ => id) (fun i => filter P (n i) (G i) (b i) (t i) (o i)) := by
  apply V19BootProofPacket.split input (V19BootProofPacket.saved O)
  · intro Y p m c eq M K
    have D := input.restrict p
    have R := V19GuardProofWire.verifier (G := fun i => G (p i)) (t := fun i => t (p i))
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
  have Q : Computes r u (fun i => (q i).encode) := V19BootProofRow.answer (t := t)
    input pub (V19BootProofAccess.memoryWidth A.toHardware input pub.time) T K B
  have I := V19BootProofAccess.send (q := q) A.toHardware input pub.time Q H
  exact ⟨I.gates,decision hf C W (t := t) input pub T B I.value⟩

theorem order {g : X → ℕ} (input : Fits r u) (H : Computes r u (digits g)) :
    Edges r u (fun i => edgeOrder (g i)) := by
  have L := count input H
  have T := V19RoutineProofData.vector (e := fun _ => ones)
    (b := fun i (a : Fin (entries (g i))) => a.val) input L (V19CircuitProofTable.index input L)
  apply T.output
  intro i
  have eq (m : ℕ) : whereAt (edgeOrder m) = List.ofFn (fun a : Fin (entries m) => a.val) := by
    have h := congrArg (@whereAt m) (List.ofFn_get (edgeOrder m))
    rw [← h,whereAt,List.map_ofFn]
    simp only [Function.comp_def,V19GuardProofBasic.pos_edge]
  exact congrArg (serial ones) (eq (g i)).symm

include C W in
theorem size (input : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits fun i => (G i).vertices)) :
    Computes r u (digits fun i => stride P (n i) (G i).vertices) :=
  times input (count input H) (plus input (number input 1) (V19HonestProofPrograms.build f C W input N).total)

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
  V19BootProofList.compile hf C W A (es := fun i => edgeOrder (G i).vertices)
    (t := fun _ _ => []) input pub (order input pub.vertices)
    (V19BootProofStore.empty input pub.vertices) K H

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
  apply V19BootProofBind.bind input L H info
  exact respond hf C W A (o := fun i => (S i).value ((h i).take (l i))) input pub B T (H.rest input L)

include hf C W in
theorem compile (input : Fits r u) (pub : Public r u n x G j)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => tag id)
      (fun i => round A P (n i) (x i) (G i) (k i) (j i) (c i)) h := by
  have L := number input 1
  have Q := V19BootProofAccess.memoryWidth A.toHardware input pub.time
  have E := V19BootProofAccess.challenge input Q H
  have B := (V19BootProofAccess.challenge input Q (H.first input L)).value
  unfold V19BootProofRound.round
  apply V19BootProofBind.bind input L H E
  exact body hf C W A input pub K B (H.rest input L)

end
end OwfCommit.V19BootProofCheck
