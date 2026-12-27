import OwfCommit.Machines.GateStreams.Commands
import OwfCommit.Machines.GateStreams.Native

/-! Compile coherent control of any computable instruction sequence with restoration of the auxiliary wires. -/
namespace OwfCommit.GateStreamCodeControl

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
open VerifierInputList (Commands)
open WordAlgorithmGather (gather)
open WordAlgorithmList (concatenate)
open WordAlgorithmData (singleton)
open GateStreamCodeCommands (Byte one cons flat substitute cnot toffoli)
open GateStreamCodeNative (rotate lifted)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n q a b c : X → ℕ} {u v : X → Word}
    {f : X → Bool} {l : X → List RawStep} {s : X → RawStep}

theorem rotation (input : Fits r u) (A : Computes r u (digits a)) (inv : Bool) :
    Commands r u (fun x => rotate (a x) inv) := by
  have t := fun b : Bool => GateStreamCodeCommands.t input (f := fun _ => b) (literal input [b]) A
  have h := GateStreamCodeCommands.h input (f := fun _ => inv) (literal input [inv]) A
  exact cons input (t true) (cons input (t true) (cons input h (cons input (t inv)
    (cons input h (cons input (t false) (one input (t false)))))))

theorem control (input : Fits r u) (Q : Computes r u (digits q)) (V : Computes r u v) :
    Commands r u (fun x => lifted (q x) (peek (v x))) := by
  have p := drop input V (number input 4)
  have A := prefixLen input p
  have B := prefixLen input (suffix input p)
  have C := prefixLen input (suffix input (suffix input p))
  have S := plus input Q (number input 1)
  have O : Computes r u (fun _ => [false]) := literal input [false]
  have H := GateStreamCodeCommands.h input O A
  have T := GateStreamCodeCommands.t input (first input (drop input V (number input 3))) S
  have C1 := cnot input O Q A
  have C2 := toffoli input O Q A B
  have U := toffoli input O Q A S
  have W := toffoli input O S B C
  apply VerifierInputStep.dispatch input V
    (out := fun x g => serial encodeStep (lifted (q x) ⟨g,(peek (v x)).inverse⟩))
  · have mid := cons input H (cons input C1 (one input H))
    exact concatenate input (concatenate input (rotation input A true) mid) (rotation input A false)
  · exact cons input U (cons input T (one input U))
  · exact one input C1
  · exact one input C2
  · exact cons input U (cons input W (cons input U (one input W)))

theorem gated (input : Fits r u) (Q : Computes r u (digits q)) (S : Byte r u s) :
    Commands r u (fun x => lifted (q x) (s x)) := by
  apply (control input Q S).output
  intro x
  have eq := VerifierInputField.peek_ok (s x) []
  rw [List.append_nil] at eq
  simp only [eq]

theorem whole (input : Fits r u) (Q : Computes r u (digits q)) (L : Commands r u l) :
    Commands r u (fun x => (l x).flatMap (lifted (q x))) := by
  apply substitute (g := fun x => lifted (q x)) input L
  intro Y p w s h U S
  exact gated h (U.seq (Q.restrict p)) S

theorem emit {ops : ∀ x, List (Step gates (2^q x))} (input : Fits r u) (Q : Computes r u (digits q))
    (L : Commands r u (fun x => (ops x).map rawStep)) :
    Commands r u (fun x => (OpeningNativeControl.word (ops x)).map rawStep) :=
  (whole input Q L).output fun x => congrArg (serial encodeStep) (GateStreamCodeNative.word (ops x)).symm

end OwfCommit.GateStreamCodeControl
