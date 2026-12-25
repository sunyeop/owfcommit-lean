import V19BridgeProofSlot
import V19BridgeProofAddress
import V19OpeningTerminalRecorded

/-! Uniform generation of all opening-arm markers, decoded labels and final tests. -/
namespace OwfCommit.V19BridgeProofMarker

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19CircuitProofTable (room lift)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19RoutineProofPredicate (Checks natEq natLt iteWord branch transfer)
open V19RoutineProofEqual (words)
open V19HonestProofBits (both neg)
open V19HonestProofCases (Bit)
open V19LastProofArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open V19SharedOpeningProgram (Hardware Query Program adaptive adaptivePhysical guarded)
open V19OpeningCommonLayoutCore (adaptiveAnswers adaptiveFit adaptiveEnv rotationWord)
open V19OpeningCommonLayout (width)
open V19BootProofRow (Public)
open V19GuardProofBasic (Traces)
open V19DecodeProofLoad (instructions)
open V19DecodeProofReport (save)

variable {X : Type} {r n p j m : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {t : ∀ i, Commitments (G i).vertices} {R : Relation} (A : Program R)

local notation "response[" i "]" => adaptiveAnswers A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "fit[" i "]" => adaptiveFit A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "size[" i "]" => adaptiveEnv A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "wires[" i "]" => width (p i) (size[i])
local notation "go[" i "]" => V19OpeningCommonLayout.word (response[i]) (fit[i])
local notation "changeBasis[" i "]" => rotationWord A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "dataAt[" i "]" => V19OpeningTerminalDecode.word A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "layoutAt[" i "]" => V19OpeningTerminalDecode.layout A (n i) (p i) (x i) (G i) (j i) (t i) (c i) (m i)

open V19BridgeProofMotor (Ready)
open V19BridgeProofAddress (message flag)
open V19BridgeProofSlot (slot)
open V19GuardProofBasic (pos)
open EdgeDephasing (Labels FullBasis)
open ResponseMeasurement (Layout)
open private OwfCommit.V19NPLocalOpening.decodeFull from V19NPLocalOpening
local notation "decoded" => OwfCommit.V19NPLocalOpening.decodeFull
variable {s : ∀ i, Fin (m i)} {e : ∀ i, Edge (G i).vertices}
local notation "L[" i "]" => layoutAt[i] false
local notation "fullAt[" i "]" => (L[i]).full.labels



theorem response_eq (n p : ℕ) (x : Word) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) (c : Word) (m : ℕ)
    (k : Coord (width p (adaptiveEnv A n p x G j t c))) :
    (V19OpeningTerminalDecode.layout A n p x G j t c m false).full.response k =
      decoded G.vertices (V19OpeningTerminalDecode.word A n p x G j t c false 0 k) := by
  simp only [V19OpeningTerminalDecode.layout,Layout.full,OwfCommit.V19NPLocalOpening.decodeFull]
  cases GraphWire.decode G.vertices (V19OpeningTerminalDecode.word A n p x G j t c false 0 k) with
  | none => rfl
  | some a => cases a <;> rfl

theorem slot_eq (n p : ℕ) (x : Word) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) (c : Word) {m : ℕ} (s : Fin m)
    (k : Coord (width p (adaptiveEnv A n p x G j t c))) :
    (V19OpeningTerminalDecode.layout A n p x G j t c m false).full.labels.measuredBit s k =
      slot G (V19OpeningTerminalDecode.word A n p x G j t c false 0 k) s.val := by
  simp only [Labels.measuredBit,FullBasis.labels,response_eq,slot]
  simp only [Layout.full,V19OpeningTerminalDecode.layout]
  cases (edgeOrder G.vertices)[s.val]? <;> rfl

theorem vector {v : X → ℕ} (a : Ready r u n p x G j t c)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i)))
    (V : Computes r u (digits v)) (le : ∀ i, v i ≤ m i) :
    Computes r u (fun i => List.ofFn (fun z : Fin (v i) =>
      (fullAt[i]).measuredBit ⟨z.val,lt_of_lt_of_le z.isLt (le i)⟩ (k i))) := by
  apply (V19BridgeProofSlot.readAll (G := G) a.input a.row.vertices a.row.graph
    (message A a false B) V).output
  intro i
  simp only [slot_eq]

theorem full_label (a : Ready r u n p x G j t c)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i)))
    (S : Computes r u (digits fun i => (s i).val))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Computes r u (fun i => (fullAt[i]).measuredBit (s i) (k i) ::
      (fullAt[i]).witness (s i) (k i)) := by
  have J := numEq S (g := fun i => (pos (e i)).val) (fun i => V19BridgeProofSlot.index (hit i))
  obtain ⟨T,U⟩ := V19BridgeProofSlot.full (e := e) a.input a.row.vertices a.row.graph
    (message A a false B) J
  apply (cat a.input T U).output
  intro i
  simp only [slot_eq]
  simp only [FullBasis.labels,response_eq,slot]
  simp only [Layout.full,V19OpeningTerminalDecode.layout,hit]
  rfl


theorem presence (a : Ready r u n p x G j t c)
    (k : ∀ i, Coord (wires[i])) (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Bit r u (fun i => (fullAt[i]).present (s i) (k i)) := by
  apply (literal a.input [true]).output
  intro i
  simp [FullBasis.labels,Layout.full,V19OpeningTerminalDecode.layout,hit]

theorem alternate (P : BitProtocol) (a : Ready r u n p x G j t c)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i)))
    (S : Computes r u (digits fun i => (s i).val))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Computes r u (fun i =>
      let o := V19OpeningTerminalRecorded.program A P (n i) (p i) (x i) (G i) (j i) (t i) (c i) (e i)
      o.bit (k i) :: o.witness (k i)) :=
  V19BridgeProofSlot.recorded (G := G) (e := e) a.input a.row.vertices a.row.graph
    (message A a false B) (message A a true B)
    (numEq S (fun i => V19BridgeProofSlot.index (hit i)))

theorem mark {b : X → Bool} {z : ∀ i, Bits (m i)} (input : Fits r u)
    (B : Bit r u b) (Z : Computes r u (fun i => List.ofFn (z i))) :
    Computes r u (fun i => List.ofFn (V19LastProofArm.flag (m i) (b i,z i))) := by
  apply (cat input B Z).output
  intro i
  simp [V19LastProofArm.flag,List.ofFn_succ]

theorem accept {b : X → Bool} {z : ∀ i, Bits (m i+1)} (input : Fits r u)
    (Z : Computes r u (fun i => List.ofFn (z i))) (B : Bit r u b) :
    Bit r u (fun i => z i 0 && decide True && b i) := by
  have L := readBit (v := z) (i := fun _ => 0) input Z (number input 0)
  apply (both input L B).output
  intro i
  simp

theorem accept_slot {b : X → Bool} {z : ∀ i, Bits (m i+1)} (input : Fits r u)
    (Z : Computes r u (fun i => List.ofFn (z i))) (S : Computes r u (digits fun i => (s i).val))
    (B : Bit r u b) :
    Bit r u (fun i => z i 0 && decide (Fin.tail (z i) (s i) = false) && b i) := by
  have L := readBit (v := z) (i := fun _ => 0) input Z (number input 0)
  have J := readBit (v := z) (i := fun i => (s i).succ) input Z (plus input S (number input 1))
  apply (both input (both input L (neg input J)) B).output
  intro i
  change [_ && (!(z i (s i).succ)) && _] =
    [_ && decide (z i (s i).succ = false) && _]
  cases z i (s i).succ <;> rfl

end
end OwfCommit.V19BridgeProofMarker
