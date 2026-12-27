import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Machines.WordAlgorithms.Find

/-! Finite routines for the geometric countdown and the per-generator slot count. The constants of the vertex envelope are fixed when the program is compiled. -/
namespace OwfCommit.ArgumentImplementationCount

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
open WordAlgorithmFrame (leading)
open WordAlgorithmScan (prefixLen)
open WordAlgorithmFind (tag)
open NPOnlineSchedule (decode)
open SequentialSoundness (logSquaredRounds)
open WordAlgorithmSum (logTwo)
open ArgumentReduction
open SharedOpeningProgram (uniformFamily uniformGenerators uniformGenerator_polynomial Program)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.NPGenerator.vertexBound from OwfCommit.Arguments.Provers.Generator

theorem decoded (k : ℕ) (tape : Bits k) :
    ones (k - leading (List.ofFn fun i => (tape i).xor true)) =
      tag ones (decode k tape) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,NPOnlineSchedule.decode]
    cases h : tape 0 with
    | false =>
      change ones (k+1 - (leading (List.ofFn fun i => (Fin.tail tape i).xor true) + 1)) =
        tag ones (decode k (Fin.tail tape))
      rw [Nat.add_sub_add_right]
      exact ih _
    | true =>
      change ones (k+1) = true::ones k
      exact List.replicate_succ

variable {X : Type} {r n k : X → ℕ} {u : X → Word}

theorem countdown {tape : ∀ x, Bits (k x)} (input : Fits r u)
    (T : Computes r u (fun x => List.ofFn (tape x))) :
    Computes r u (fun x => tag ones (decode (k x) (tape x))) := by
  have K : Computes r u (digits k) := numEq (len input T) (fun _ => List.length_ofFn)
  have B : Computes r u (fun x => List.ofFn (fun _ : Fin (k x) => true)) :=
    K.output (fun _ => (List.ofFn_const _ true).symm)
  have F := xorWords input T B
  exact (minus input K (prefixLen input F)).output (fun _ => decoded ..)

theorem rounds (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => logSquaredRounds (n x)) :=
  maximum input (number input 1) (power input (logTwo input N) 2)

variable {K : ReductionModel} {R : Relation}
  (D : WitnessPreservingReduction K R) (A : Program R)
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "size" => @uniformGenerator_polynomial R

theorem vertices (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => NPGenerator.vertices U gen D size A (n x)) := by
  let v := (OwfCommit.NPGenerator.vertexBound U gen D size A).val
  exact times input (number input (v.1+1)) (power input (plus input N (number input 1)) v.2)

theorem coinCount (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => NPGenerator.coinCount U gen D size A (n x)) :=
  logTwo input (power input (vertices D A input N) 2)

end OwfCommit.ArgumentImplementationCount
