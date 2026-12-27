import OwfCommit.Arguments.Implementation.Writer
import OwfCommit.Machines.GateStreams.Control
import OwfCommit.Opening.OpeningCommonLayout

/-! Compile controlled calls after inserting the extra private wire and extending the environment to the common width. -/
namespace OwfCommit.ArgumentImplementationGrow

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
open FiniteGateSet
open GateStream (rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open FiniteFlagPhase SZKPhaseToggle
open OpeningCommonLayoutPadding (grow)
open ArgumentImplementationPad (block original)
open VerifierInputLoad (instructions cast_raw)
open CHVStartupWirePadding (padWord padStep)
open CHVStartupRoutingWires (routeWord)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding
open private OwfCommit.OpeningNativeSourceCall.resized OwfCommit.OpeningNativeSourceCall.sizeEq
  from OwfCommit.Opening.OpeningNativeSourceCall

theorem pad_raw {q : ℕ} (s : ℕ) (l : List (Step gates (2^q))) :
    (padWord s l).map rawStep = l.map rawStep := by
  simp [padWord,List.map_map,Function.comp_def]

theorem grow_raw {p e : ℕ} (W : SharedOpening.Word (2^p) (2^p)) (le : W.env ≤ e) :
    instructions (grow W le) = (block W 1).raw.forward := by
  unfold instructions grow OpeningCommonLayoutPadding.pad
  simp only [OwfCommit.OpeningCommonLayoutPadding.castWord,cast_raw]
  exact pad_raw (e-W.env) (routeWord p 1 W.env (original W))

variable {X : Type} {r p e : X → ℕ} {u : X → Word}

theorem grow_code (W : ∀ x, SharedOpening.Word (2^p x) (2^p x))
    (le : ∀ x, (W x).env ≤ e x) (input : Fits r u) (P : Computes r u (digits p))
    (S : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Commands r u (fun x => instructions (grow (W x) (le x))) := by
  have R := ArgumentImplementationWriter.widened (W := W) input P (number input 1) S V
  exact R.forward.output fun x => congrArg (serial encodeStep) (grow_raw (W x) (le x)).symm

theorem call (W : ∀ x, SharedOpening.Word (2^p x) (2^p x))
    (input : Fits r u) (P : Computes r u (digits p))
    (E : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Commands r u (fun x => (OpeningNativeSourceCall.word (W x)).map rawStep) := by
  unfold OpeningNativeSourceCall.word
  apply GateStreamCodeControl.emit input (plus input P E)
  apply V.output
  intro x
  exact congrArg (serial encodeStep)
    (cast_raw (OwfCommit.OpeningNativeSourceCall.sizeEq (W x)) (W x).gates).symm

end OwfCommit.ArgumentImplementationGrow
