import V19HonestProofBits
import V19RoutineProofTotal
import V19UniformInverter

/-! Compute the exact classical evaluator for every bounded execution, including timeout and length mismatch. -/
namespace OwfCommit.V19HonestProofClassical

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19UniformInverter (ClassicalCode inputWord)
open V19Parameters (pad inputWidth image)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} (C : ClassicalCode d)

def returned (n : ℕ) (v : Bits n) :=
  V19RoutineProofTotal.output (C.machine.run n (inputWord n v))

theorem result (n : ℕ) (v : Bits n) :
    List.ofFn (C.eval n v) =
      if (returned C n v).length = d n then returned C n v else List.replicate (d n) false := by
  cases h : C.machine.run n (inputWord n v) with
  | none =>
    by_cases z : d n = 0
    · simp [h,returned,V19RoutineProofTotal.output,z]
    · simp [ClassicalCode.eval,h,returned,V19RoutineProofTotal.output,Ne.symm z]
  | some a =>
    by_cases len : a.output.length = d n
    · rw [C.eval_valid n v h len]
      simp [returned,V19RoutineProofTotal.output,h,len]
    · simp [ClassicalCode.eval,h,returned,V19RoutineProofTotal.output,len]

variable {X : Type} {r n k : X → ℕ} {u : X → Word} {v : ∀ x, Bits (n x)}

theorem evaluate (input : Fits r u) (V : Computes r u (fun x => List.ofFn (v x)))
    (D : Computes r u (digits fun x => d (n x))) :
    Computes r u (fun x => List.ofFn (C.eval (n x) (v x))) := by
  have N := width input V
  have arg : Computes r u (fun x => inputWord (n x) (v x)) := by
    apply (V19RoutineProofPair.mk input N V).output
    intro x
    simp [inputWord,pair,pack,ones,V19GateStream.unary]
  have out : Computes r u (fun x => returned C (n x) (v x)) :=
    (V19RoutineProofTotal.machine input C.machine arg N).2.1
  apply (eqWord input (len input out) D out (uniformBits input D false)).output
  intro x
  rw [result]

theorem padding (input : Fits r u) (V : Computes r u (fun x => List.ofFn (v x)))
    (K : Computes r u (digits k)) :
    Computes r u (fun x => pad (k x) (v x)) :=
  cat input V (uniformBits input (minus input K (width input V)) false)

end OwfCommit.V19HonestProofClassical
