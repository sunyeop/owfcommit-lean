import OwfCommit.Protocol.HonestImplementation.Bits
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.OneWayness.UniformInverter

/-! Compute the exact classical evaluator for every bounded execution, including timeout and length mismatch. -/
namespace OwfCommit.HonestImplementationClassical

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open UniformInverter (ClassicalCode inputWord)
open ThresholdParameters (pad inputWidth image)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} (C : ClassicalCode d)

def returned (n : ℕ) (v : Bits n) :=
  WordAlgorithmTotal.output (C.machine.run n (inputWord n v))

theorem result (n : ℕ) (v : Bits n) :
    List.ofFn (C.eval n v) =
      if (returned C n v).length = d n then returned C n v else List.replicate (d n) false := by
  cases h : C.machine.run n (inputWord n v) with
  | none =>
    by_cases z : d n = 0
    · simp [h,returned,WordAlgorithmTotal.output,z]
    · simp [ClassicalCode.eval,h,returned,WordAlgorithmTotal.output,Ne.symm z]
  | some a =>
    by_cases len : a.output.length = d n
    · rw [C.eval_valid n v h len]
      simp [returned,WordAlgorithmTotal.output,h,len]
    · simp [ClassicalCode.eval,h,returned,WordAlgorithmTotal.output,len]

variable {X : Type} {r n k : X → ℕ} {u : X → Word} {v : ∀ x, Bits (n x)}

theorem evaluate (input : Fits r u) (V : Computes r u (fun x => List.ofFn (v x)))
    (D : Computes r u (digits fun x => d (n x))) :
    Computes r u (fun x => List.ofFn (C.eval (n x) (v x))) := by
  have N := width input V
  have arg : Computes r u (fun x => inputWord (n x) (v x)) := by
    apply (WordAlgorithmPair.mk input N V).output
    intro x
    simp [inputWord,pair,pack,ones,GateStream.unary]
  have out : Computes r u (fun x => returned C (n x) (v x)) :=
    (WordAlgorithmTotal.machine input C.machine arg N).2.1
  apply (eqWord input (len input out) D out (uniformBits input D false)).output
  intro x
  rw [result]

theorem padding (input : Fits r u) (V : Computes r u (fun x => List.ofFn (v x)))
    (K : Computes r u (digits k)) :
    Computes r u (fun x => pad (k x) (v x)) :=
  cat input V (uniformBits input (minus input K (width input V)) false)

end OwfCommit.HonestImplementationClassical
