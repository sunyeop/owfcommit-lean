import OwfCommit.Arguments.Implementation.Borrow
import OwfCommit.Arguments.Implementation.Grow
import OwfCommit.Machines.InstructionReading.Reverse

/-! The canonical reflection tests every environment wire and the scratch flag for zero. Emit the negative controls, the borrowed toggle and the exact controlled conjugation. -/
namespace OwfCommit.ArgumentImplementationExchange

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
open OpeningNativeCanonical (controls spare distinct)
open RewindCompilerTree (Node)
open ArgumentImplementationBorrow (Arguments)
open VerifierInputLoad (instructions)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.OpeningNativeExchange.negated OwfCommit.OpeningNativeExchange.toggles
  from OwfCommit.Opening.OpeningNativeExchange

def node (p e : ℕ) : Node := ⟨p+e+1,p,e,p+e,0⟩

theorem addresses (p e : ℕ) : (controls p e).map Fin.val = (node p e).controls := by
  rw [controls,List.map_cons,List.map_map]
  exact congrArg (List.cons (p+e+1)) (RewindCompilerTree.addresses p e)

def flips (p e : ℕ) := reversibleWord ((controls p e).map xToggle)

theorem flips_raw (p e : ℕ) : (flips p e).map rawStep =
    ⟨.x (p+e+1),false⟩ :: List.ofFn (fun i : Fin e => ⟨.x (p+i.val),false⟩) := by
  simp only [flips,reversibleWord,controls,List.map_cons,List.map_map,List.ofFn_eq_map]
  rfl

variable {X : Type} {r p e : X → ℕ} {u : X → Word}

theorem negatives (input : Fits r u) (P : Computes r u (digits p)) (E : Computes r u (digits e)) :
    Commands r u (fun x => (flips (p x) (e x)).map rawStep) := by
  have h := room input E
  have head := GateStreamCodeCommands.x input (f := fun _ => false) (literal input [false])
    (plus input (plus input P E) (number input 1))
  have index := plus h (lift input E P) (GateArithmeticTable.index input E)
  have v := GateStreamCodeCommands.x h (f := fun _ => false) (literal h [false]) index
  have tail := WordAlgorithmData.vector (e := fun _ => encodeStep)
    (b := fun x (i : Fin (e x)) => (⟨.x (p x+i.val),false⟩ : RawStep)) input E v
  exact (GateStreamCodeCommands.cons input head tail).output fun _ =>
    congrArg (serial encodeStep) (flips_raw ..).symm

theorem exchange (positive : ∀ x, 0 < p x) (input : Fits r u)
    (P : Computes r u (digits p)) (E : Computes r u (digits e)) :
    Commands r u (fun x => (OpeningNativeExchange.word (controls (p x) (e x)) (fun _ => false)
      (enableWire (p x+e x)) (spare (e x) (positive x)) (distinct (e x) (positive x))).map rawStep) := by
  have base := plus input P E
  have Q := plus input base (number input 2)
  have args : Arguments r u (fun x => node (p x) (e x)) :=
    ⟨plus input base (number input 1),P,E,base,number input 0⟩
  have mid := ArgumentImplementationBorrow.generate (fun x => controls (p x) (e x))
    (fun x => enableWire (p x+e x)) (fun x => spare (e x) (positive x))
    (fun x => distinct (e x) (positive x)) input Q args
    (by intro x; simp [Node.Fits,node])
    (fun _ => addresses ..) (fun _ => rfl) (fun _ => rfl)
  have neg := negatives input P E
  apply (concatenate input (concatenate input neg mid) neg).output
  intro x
  simp only [OpeningNativeExchange.word,OwfCommit.OpeningNativeExchange.toggles,
    OwfCommit.OpeningNativeExchange.negated,Bool.not_false,List.filter_true,flips,
    reversibleWord,List.map_append]

theorem canonical (W : ∀ x, SharedOpening.Word (2^p x) (2^p x))
    (positive : ∀ x, 0 < p x) (input : Fits r u) (P : Computes r u (digits p))
    (E : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Commands r u (fun x => (OpeningNativeCanonical.word (positive x) (W x)).map rawStep) := by
  have fwd := ArgumentImplementationGrow.call W input P E V
  have rev := InstructionReaderReverse.inverse input fwd
  have mid := exchange positive input P E
  apply (concatenate input (concatenate input rev mid) fwd).output
  intro x
  simp only [OpeningNativeCanonical.word,OpeningNativeExchange.reflection,
    List.map_append,InstructionReaderReverse.inverse_map]

end OwfCommit.ArgumentImplementationExchange
