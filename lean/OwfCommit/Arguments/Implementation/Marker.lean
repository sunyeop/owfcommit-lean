import OwfCommit.Arguments.Implementation.Slot
import OwfCommit.Arguments.Implementation.Address
import OwfCommit.Opening.OpeningTerminalRecorded

/-! Uniform generation of all opening-arm markers, decoded labels and final tests. -/
namespace OwfCommit.ArgumentImplementationMarker

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open WordAlgorithmPredicate (Checks natEq natLt iteWord branch transfer)
open WordAlgorithmEqual (words)
open HonestImplementationBits (both neg)
open HonestImplementationCases (Bit)
open TerminalCircuitArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open SharedOpeningProgram (Hardware Query Program adaptive adaptivePhysical guarded)
open OpeningCommonLayoutCore (adaptiveAnswers adaptiveFit adaptiveEnv rotationWord)
open OpeningCommonLayout (width)
open ProverInitializationRow (Public)
open GraphAccessBasic (Traces)
open VerifierInputLoad (instructions)
open VerifierInputReport (save)

variable {X : Type} {r n p j m : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {t : ∀ i, Commitments (G i).vertices} {R : Relation} (A : Program R)

local notation "response[" i "]" => adaptiveAnswers A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "fit[" i "]" => adaptiveFit A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "size[" i "]" => adaptiveEnv A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "wires[" i "]" => width (p i) (size[i])
local notation "go[" i "]" => OpeningCommonLayout.word (response[i]) (fit[i])
local notation "changeBasis[" i "]" => rotationWord A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "dataAt[" i "]" => OpeningTerminalDecode.word A (n i) (p i) (x i) (G i) (j i) (t i) (c i)
local notation "layoutAt[" i "]" => OpeningTerminalDecode.layout A (n i) (p i) (x i) (G i) (j i) (t i) (c i) (m i)

open ArgumentImplementationMotor (Ready)
open ArgumentImplementationAddress (message flag)
open ArgumentImplementationSlot (slot)
open GraphAccessBasic (pos)
open EdgeDephasing (Labels FullBasis)
open ResponseMeasurement (Layout)
open private OwfCommit.NPLocalOpening.decodeFull from OwfCommit.Arguments.Provers.LocalOpening
local notation "decoded" => OwfCommit.NPLocalOpening.decodeFull
variable {s : ∀ i, Fin (m i)} {e : ∀ i, Edge (G i).vertices}
local notation "L[" i "]" => layoutAt[i] false
local notation "fullAt[" i "]" => (L[i]).full.labels



theorem response_eq (n p : ℕ) (x : Word) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) (c : Word) (m : ℕ)
    (k : Coord (width p (adaptiveEnv A n p x G j t c))) :
    (OpeningTerminalDecode.layout A n p x G j t c m false).full.response k =
      decoded G.vertices (OpeningTerminalDecode.word A n p x G j t c false 0 k) := by
  simp only [OpeningTerminalDecode.layout,Layout.full,OwfCommit.NPLocalOpening.decodeFull]
  cases GraphWire.decode G.vertices (OpeningTerminalDecode.word A n p x G j t c false 0 k) with
  | none => rfl
  | some a => cases a <;> rfl

theorem slot_eq (n p : ℕ) (x : Word) (G : GraphInstance) (j : ℕ)
    (t : Commitments G.vertices) (c : Word) {m : ℕ} (s : Fin m)
    (k : Coord (width p (adaptiveEnv A n p x G j t c))) :
    (OpeningTerminalDecode.layout A n p x G j t c m false).full.labels.measuredBit s k =
      slot G (OpeningTerminalDecode.word A n p x G j t c false 0 k) s.val := by
  simp only [Labels.measuredBit,FullBasis.labels,response_eq,slot]
  simp only [Layout.full,OpeningTerminalDecode.layout]
  cases (edgeOrder G.vertices)[s.val]? <;> rfl

theorem vector {v : X → ℕ} (a : Ready r u n p x G j t c)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i)))
    (V : Computes r u (digits v)) (le : ∀ i, v i ≤ m i) :
    Computes r u (fun i => List.ofFn (fun z : Fin (v i) =>
      (fullAt[i]).measuredBit ⟨z.val,lt_of_lt_of_le z.isLt (le i)⟩ (k i))) := by
  apply (ArgumentImplementationSlot.readAll (G := G) a.input a.row.vertices a.row.graph
    (message A a false B) V).output
  intro i
  simp only [slot_eq]

theorem full_label (a : Ready r u n p x G j t c)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i)))
    (S : Computes r u (digits fun i => (s i).val))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Computes r u (fun i => (fullAt[i]).measuredBit (s i) (k i) ::
      (fullAt[i]).witness (s i) (k i)) := by
  have J := numEq S (g := fun i => (pos (e i)).val) (fun i => ArgumentImplementationSlot.index (hit i))
  obtain ⟨T,U⟩ := ArgumentImplementationSlot.full (e := e) a.input a.row.vertices a.row.graph
    (message A a false B) J
  apply (cat a.input T U).output
  intro i
  simp only [slot_eq]
  simp only [FullBasis.labels,response_eq,slot]
  simp only [Layout.full,OpeningTerminalDecode.layout,hit]
  rfl


theorem presence (a : Ready r u n p x G j t c)
    (k : ∀ i, Coord (wires[i])) (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Bit r u (fun i => (fullAt[i]).present (s i) (k i)) := by
  apply (literal a.input [true]).output
  intro i
  simp [FullBasis.labels,Layout.full,OpeningTerminalDecode.layout,hit]

theorem alternate (P : BitProtocol) (a : Ready r u n p x G j t c)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i)))
    (S : Computes r u (digits fun i => (s i).val))
    (hit : ∀ i, (edgeOrder (G i).vertices)[(s i).val]? = some (e i)) :
    Computes r u (fun i =>
      let o := OpeningTerminalRecorded.program A P (n i) (p i) (x i) (G i) (j i) (t i) (c i) (e i)
      o.bit (k i) :: o.witness (k i)) :=
  ArgumentImplementationSlot.recorded (G := G) (e := e) a.input a.row.vertices a.row.graph
    (message A a false B) (message A a true B)
    (numEq S (fun i => ArgumentImplementationSlot.index (hit i)))

theorem mark {b : X → Bool} {z : ∀ i, Bits (m i)} (input : Fits r u)
    (B : Bit r u b) (Z : Computes r u (fun i => List.ofFn (z i))) :
    Computes r u (fun i => List.ofFn (TerminalCircuitArm.flag (m i) (b i,z i))) := by
  apply (cat input B Z).output
  intro i
  simp [TerminalCircuitArm.flag,List.ofFn_succ]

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
end OwfCommit.ArgumentImplementationMarker
