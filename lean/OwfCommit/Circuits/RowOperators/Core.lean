import OwfCommit.Circuits.RowOperators.Exchange
import OwfCommit.Simulation.PhaseCompiler.Endpoint
import OwfCommit.Simulation.VerifierInput.Block
import OwfCommit.Machines.WordAlgorithms.Total

/-! Extract the forward comparison and its initial X gates from the
already uniform zero-phase word. Their concatenation exchanges the
two control values exactly on the blank record. -/
namespace OwfCommit.RowOperatorCore

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSub
open WordAlgorithmList (concatenate prefixPart)
open WordAlgorithmSequence (serial)
open WordAlgorithmRelease (literal)
open GateArithmeticPacket (cat)
open VerifierInputBlock (Fields typed)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep encode decode_encode)
open CanonicalPhaseWords (zeroWord zeroWord_eq)
open CanonicalFlagCoordinates (workspaceControls cleanBit spareBit controls_nodup)
open SZKPhaseToggle (borrowed)
open FiniteGateSet (xToggle)
open FiniteFlagPhase (reversibleWord zeroWorkspace computePhase)
open RowOperatorExchange (core)
open RewindCompilerAssemble (source)
open private OwfCommit.OpeningNativeExchange.toggles
  OwfCommit.OpeningNativeExchange.negated from OwfCommit.Opening.OpeningNativeExchange

set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

def emptyProgram (k : ℕ) (pos : 0 < k) : PhysicalWorkspace.Program 1 := ⟨k,pos,[]⟩

variable {X : Type} {r k : X → ℕ} {u : X → Word}

theorem phase (input : Fits r u) (K : Computes r u (digits k)) (pos : ∀ x, 0 < k x) :
    Commands r u (fun x => (zeroWord 0 (k x)).map rawStep) := by
  let B := fun x => emptyProgram (k x) (pos x)
  have V : Computes r u (fun x => source (B x)) :=
    cat input (cat input (literal input (GateStream.unary (Nat.clog 2 1)))
      (VerifierInputField.unary input K)) (literal input [false])
  obtain ⟨M,out⟩ := RewindCompilerEndpoint.postprocessor
  have R : Computes r u (fun x => encode (B x).block) := by
    apply (WordAlgorithmTotal.machine input M V (HonestImplementationBits.len input V)).2.1.output
    intro x
    obtain ⟨z,ran,ok⟩ := out (B x)
    rw [ran]
    exact ok
  have F : Fields r u (fun x => (B x).block) := typed input R (fun _ => decode_encode _)
  have G : Commands r u (fun x => (zeroWord (Nat.clog 2 1) (k x)).map rawStep) := F.zeroPhase
  rw [show Nat.clog 2 1 = 0 by simp] at G
  exact G

theorem takeParts {A : Type} (a b r : List A) :
    (a ++ b ++ r).take (a ++ b).length ++ (a ++ b ++ r).take a.length = a ++ b ++ a := by
  rw [List.take_left,List.append_assoc a b r,List.take_left]

theorem extract (k : ℕ) :
    let z := (zeroWord 0 k).map rawStep
    z.take ((z.length-2+1)/2) ++ z.take k = (core k).map rawStep := by
  let a := (workspaceControls 0 k).map xToggle
  let b := borrowed (workspaceControls 0 k) (cleanBit 0 k) (spareBit 0 k) (controls_nodup 0 k)
  let l := reversibleWord (a ++ b)
  have ne : OwfCommit.OpeningNativeExchange.negated (workspaceControls 0 k)
      (fun _ => false) = workspaceControls 0 k := by
    simp [OwfCommit.OpeningNativeExchange.negated]
  have c : core k = reversibleWord (a ++ b ++ a) := by
    simp only [core,OpeningNativeExchange.word,OwfCommit.OpeningNativeExchange.toggles,ne]
    rfl
  rw [zeroWord_eq,zeroWorkspace,c]
  dsimp only
  rw [List.length_map,FiniteFlagPhase.computePhase_length]
  have h : (2*l.length + 2 - 2 + 1)/2 = l.length := by omega
  change ((computePhase l (cleanBit 0 k)).map rawStep).take ((2*l.length+2-2+1)/2) ++
    ((computePhase l (cleanBit 0 k)).map rawStep).take k = _
  rw [h]
  let r := FiniteFlagPhase.mark (cleanBit 0 k) ++ SimulatorCost.backward l
  have t := takeParts ((reversibleWord a).map rawStep) ((reversibleWord b).map rawStep) (r.map rawStep)
  simpa only [computePhase,List.append_assoc,List.map_append,List.length_map,l,
    reversibleWord,List.length_append,a,workspaceControls,List.length_finRange,r] using t

theorem commands (input : Fits r u) (K : Computes r u (digits k)) (pos : ∀ x, 0 < k x) :
    Commands r u (fun x => (core (k x)).map rawStep) := by
  have Z := phase input K pos
  have H := WordAlgorithmCompare.half input
    (minus input (WordAlgorithmSequence.count input Z) (number input 2))
  exact (concatenate input (prefixPart input Z H) (prefixPart input Z K)).output
    (fun x => congrArg (serial encodeStep) (extract (k x)))

end OwfCommit.RowOperatorCore
