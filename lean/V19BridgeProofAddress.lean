import V19BridgeProofMotor
import V19BridgeProofSector
import V19GuardProofWire

/-! Apply the guarded verifier to the decoded, physically selected response. -/
namespace OwfCommit.V19BridgeProofAddress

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
open V19OpeningCommonLayout (address)
open V19OpeningCommonLayoutPadding (environment)
open private OwfCommit.V19OpeningCommonLayout.branchFlags from V19OpeningCommonLayout

theorem message (a : Ready r u n p x G j t c) (b : Bool)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i))) :
    Computes r u (fun i => dataAt[i] b 0 (k i)) := by
  let z := fun i => (address (p i) (size[i])).symm (k i)
  let h := fun i => (environment (fit[i] b)).symm (z i).1.2
  have D := (V19BridgeProofMotor.describe A a b).1
  have S := V19BridgeProofSector.physical (i := k) (fun i => fit[i] b) b a.input
    a.width D (V19BridgeProofMotor.env A a) B
  have L := V19BridgeProofMotor.report A a b (k := fun i => (h i).1) S.1
  apply (iteWord a.input S.2 L (literal a.input [])).output
  intro i
  simp only [V19OpeningTerminalDecode.word,V19OpeningTerminalDecode.outcome,
    OwfCommit.V19OpeningCommonLayout.branchFlags,z,h]
  split <;> rfl

open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

local notation "P" => V19PublicTheorem.protocol I.wire f

include hf C W in
theorem flag (a : Ready r u n p x G j t c) (b : Bool)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i))) :
    Bit r u (fun i => (layoutAt[i] b).flag P (n i) b (k i)) :=
  V19GuardProofWire.verifier (G := G) (t := t) (b := fun _ => b) hf C W a.input a.row.time
    a.row.vertices a.row.graph a.history (literal a.input [b]) (message A a b B)

end
end OwfCommit.V19BridgeProofAddress
