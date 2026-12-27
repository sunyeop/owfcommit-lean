import OwfCommit.Circuits.RowOperators.Core
import OwfCommit.Machines.InstructionReading.Reverse
import OwfCommit.Circuits.Wiring.Commands

/-! Uniform instructions for the joint register exchange and word reversal. -/
namespace OwfCommit.RowOperatorCode

open SimulatorCost
open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSub
open WordAlgorithmTable (Given)
open WordAlgorithmSum (testLt)
open GateArithmeticTable (room index lift)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open RowOperatorExchange (route core exchange)
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k w n : X → ℕ} {u : X → Word}

theorem inverse (input : Fits r u) {l : ∀ x, Steps (n x)}
    (C : Commands r u (fun x => (l x).map rawStep)) :
    Commands r u (fun x => (backward (l x)).map rawStep) :=
  (InstructionReaderReverse.inverse input C).output fun x =>
    congrArg (serial encodeStep) (InstructionReaderReverse.inverse_map (l x)).symm

theorem mapped (input : Fits r u) (P : Computes r u (digits p))
    (K : Computes r u (digits k)) (W : Computes r u (digits w)) :
    Given r u (fun x => 0 + k x + 2)
      (fun x i => ones ((route (p x) (k x) (w x)) i).val) := by
  have N := plus input (plus input (number input 0) K) (number input 2)
  have T := plus input (plus input P K) W
  have A := room input N
  have I := index input N
  have L := number A 2
  exact testLt A I L (plus A (lift input N T) I)
    (plus A (lift input N P) (minus A I L))

theorem swap (input : Fits r u) (P : Computes r u (digits p))
    (K : Computes r u (digits k)) (W : Computes r u (digits w)) (pos : ∀ x, 0 < k x) :
    Commands r u (fun x => (exchange (p x) (k x) (w x)).map rawStep) := by
  have N := plus input (plus input (number input 0) K) (number input 2)
  have Q := plus input (plus input (plus input P K) W) (number input 2)
  exact CircuitWiringCommands.commands (fun x => route (p x) (k x) (w x))
    (fun x => core (k x)) input N Q (mapped input P K W)
    (RowOperatorCore.commands input K pos)

end OwfCommit.RowOperatorCode
