import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Arguments.Implementation.Pad
import OwfCommit.Circuits.Wiring.Commands

/-! Compute the widened word by moving every environmental address past the private spectator wires. The forward list has the same number of primitive gates. -/
namespace OwfCommit.ArgumentImplementationWriter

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
open FiniteGateSet (gates)
open CHVStartupRoutingWires (wireRoute routeWord wireRoute_data wireRoute_work)
open ArgumentImplementationPad (block original)
open VerifierInputList (Commands)
open VerifierInputBlock (Fields)
open VerifierInputLoad (instructions)
open GateStream (Block rawStep encodeStep)
open GateArithmeticTable (room lift)
open SimulatorCost (Step)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

def route (p k e : ℕ) : Fin (p+e) ↪ Fin (p+k+e) where
  toFun i := wireRoute p k e (Fin.castAdd k i)
  inj' _ _ h := Fin.ext (congrArg (fun i : Fin (p+e+k) => i.val) ((wireRoute p k e).injective h))

theorem address (p k e : ℕ) (i : Fin (p+e)) :
    (route p k e i).val = if i.val < p then i.val else i.val+k := by
  change (wireRoute p k e (Fin.castAdd k i)).val = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [wireRoute_data]
    simp [j.isLt]
  · rw [wireRoute_work]
    simp only [Fin.val_natAdd,ite_eq_right (by omega : ¬ p+j.val < p)]
    omega

theorem route_eq (p k e : ℕ) (l : List (Step gates (2^(p+e)))) :
    CircuitWiring.rename (route p k e) l = routeWord p k e l := by
  unfold CircuitWiring.rename routeWord CHVStartupRoutingWires.renameWord CHVStartupWirePadding.padWord
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨⟨q,d,g⟩,b⟩ _
  obtain rfl : q = p+e := Nat.pow_right_injective Nat.one_lt_two d
  cases g <;> rfl

variable {X : Type} {r p k e : X → ℕ} {u : X → Word}

theorem given (input : Fits r u) (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (E : Computes r u (digits e)) :
    Given r u (fun x => p x+e x) (fun x i => ones (route (p x) (k x) (e x) i).val) := by
  have N := plus input P E
  have h := room input N
  have J := GateArithmeticTable.index input N
  have A := lift input N P
  have B := lift input N K
  apply (WordAlgorithmSum.testLt h J A J (plus h J B)).output
  intro i
  exact congrArg ones (address ..).symm

open private OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding

theorem raw {p : ℕ} (W : SharedOpening.Word (2^p) (2^p)) :
    (original W).map rawStep = instructions W :=
  VerifierInputLoad.cast_raw (pow_add 2 p W.env).symm W.gates

theorem widened {W : ∀ x, SharedOpening.Word (2^p x) (2^p x)} (input : Fits r u)
    (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (E : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Fields r u (fun x => block (W x) (k x)) := by
  let e := fun x => (W x).env
  have Q := plus input (plus input P K) E
  have R : Commands r u (fun x => (original (W x)).map rawStep) :=
    V.output fun x => congrArg (WordAlgorithmSequence.serial encodeStep) (raw (W x)).symm
  have C := CircuitWiringCommands.commands (fun x => route (p x) (k x) (e x))
    (fun x => original (W x)) input (plus input P E) Q (given input P K E) R
  refine ⟨Q,C.output ?_,literal input [false],literal input [false]⟩
  intro x
  dsimp only
  rw [route_eq]
  rfl

end OwfCommit.ArgumentImplementationWriter
