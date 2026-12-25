import V19BridgeProofWriter
import V19SelectProofControl
import V19OpeningCommonLayout

/-! Compile controlled calls after inserting the extra private wire and extending the environment to the common width. -/
namespace OwfCommit.V19BridgeProofGrow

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
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19FiniteFlagPhase V19SZKPhaseToggle
open V19OpeningCommonLayoutPadding (grow)
open V19BridgeProofPad (block original)
open V19DecodeProofLoad (instructions cast_raw)
open V19CHVStartupWirePadding (padWord padStep)
open V19CHVStartupRoutingWires (routeWord)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.V19OpeningCommonLayoutPadding.castWord from V19OpeningCommonLayoutPadding
open private OwfCommit.V19OpeningNativeSourceCall.resized OwfCommit.V19OpeningNativeSourceCall.sizeEq
  from V19OpeningNativeSourceCall

theorem pad_raw {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) :
    (padWord s l).map rawStep = l.map rawStep := by
  simp [padWord,List.map_map,Function.comp_def]

theorem grow_raw {p e : ℕ} (W : V19SharedOpening.Word (2^p) (2^p)) (le : W.env ≤ e) :
    instructions (grow W le) = (block W 1).raw.forward := by
  unfold instructions grow V19OpeningCommonLayoutPadding.pad
  simp only [OwfCommit.V19OpeningCommonLayoutPadding.castWord,cast_raw]
  exact pad_raw (e-W.env) (routeWord p 1 W.env (original W))

variable {X : Type} {r p e : X → ℕ} {u : X → Word}

theorem grow_code (W : ∀ x, V19SharedOpening.Word (2^p x) (2^p x))
    (le : ∀ x, (W x).env ≤ e x) (input : Fits r u) (P : Computes r u (digits p))
    (S : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Commands r u (fun x => instructions (grow (W x) (le x))) := by
  have R := V19BridgeProofWriter.widened (W := W) input P (number input 1) S V
  exact R.forward.output fun x => congrArg (serial encodeStep) (grow_raw (W x) (le x)).symm

theorem call (W : ∀ x, V19SharedOpening.Word (2^p x) (2^p x))
    (input : Fits r u) (P : Computes r u (digits p))
    (E : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Commands r u (fun x => (V19OpeningNativeSourceCall.word (W x)).map rawStep) := by
  unfold V19OpeningNativeSourceCall.word
  apply V19SelectProofControl.emit input (plus input P E)
  apply V.output
  intro x
  exact congrArg (serial encodeStep)
    (cast_raw (OwfCommit.V19OpeningNativeSourceCall.sizeEq (W x)) (W x).gates).symm

end OwfCommit.V19BridgeProofGrow
