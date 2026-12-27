import OwfCommit.Arguments.Implementation.Motor
import OwfCommit.Arguments.Implementation.Sector
import OwfCommit.Arguments.GraphAccess.Wire

/-! Apply the guarded verifier to the decoded, physically selected response. -/
namespace OwfCommit.ArgumentImplementationAddress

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
open OpeningCommonLayout (address)
open OpeningCommonLayoutPadding (environment)
open private OwfCommit.OpeningCommonLayout.branchFlags from OwfCommit.Opening.OpeningCommonLayout

theorem message (a : Ready r u n p x G j t c) (b : Bool)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i))) :
    Computes r u (fun i => dataAt[i] b 0 (k i)) := by
  let z := fun i => (address (p i) (size[i])).symm (k i)
  let h := fun i => (environment (fit[i] b)).symm (z i).1.2
  have D := (ArgumentImplementationMotor.describe A a b).1
  have S := ArgumentImplementationSector.physical (i := k) (fun i => fit[i] b) b a.input
    a.width D (ArgumentImplementationMotor.env A a) B
  have L := ArgumentImplementationMotor.report A a b (k := fun i => (h i).1) S.1
  apply (iteWord a.input S.2 L (literal a.input [])).output
  intro i
  simp only [OpeningTerminalDecode.word,OpeningTerminalDecode.outcome,
    OwfCommit.OpeningCommonLayout.branchFlags,z,h]
  split <;> rfl

open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

local notation "P" => PublicTheorem.protocol I.wire f

include hf C W in
theorem flag (a : Ready r u n p x G j t c) (b : Bool)
    {k : ∀ i, Coord (wires[i])} (B : Computes r u (fun i => desc (k i))) :
    Bit r u (fun i => (layoutAt[i] b).flag P (n i) b (k i)) :=
  GraphAccessWire.verifier (G := G) (t := t) (b := fun _ => b) hf C W a.input a.row.time
    a.row.vertices a.row.graph a.history (literal a.input [b]) (message A a b B)

end
end OwfCommit.ArgumentImplementationAddress
