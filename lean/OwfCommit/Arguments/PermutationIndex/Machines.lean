import OwfCommit.Arguments.PermutationIndex.Route
import OwfCommit.Protocol.HonestImplementation.Peek

/-! Two fixed machines produce the comparison operand and the selected permutation table. Their clocks are indexed by physical input length. -/
namespace OwfCommit.PermutationIndexMachines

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
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open WordAlgorithmSequence (Data serial total serial_size total_ofFn)
open HonestImplementationJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open PermutationIndexDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
open PermutationIndexReduce (shrink)
open HonestImplementationCases (Bit)
open PermutationIndexTable (tableOf perm bump digit)
open UniformWordMachine (Machine)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def query (h : ℕ) (s : Bool × Trial h) := pack h (s.1 :: List.ofFn s.2)

def answer (h : ℕ) (s : Bool × Trial h) := serial ones (tableOf (PermutationTapeMachine.finish h s))

structure Arithmetic where
  limit : Machine
  route : Machine
  limit_ok : ∀ h, Outputs limit (ones h).length (ones h) (List.ofFn (PermutationTapeMachine.limit h))
  route_ok : ∀ h s, Outputs route (query h s).length (query h s) (answer h s)

theorem limits : ∃ M : Machine, ∀ h,
    Outputs M (ones h).length (ones h) (List.ofFn (PermutationTapeMachine.limit h)) := by
  let r := fun h => (ones h).length
  have input : Fits r (digits (id : ℕ → ℕ)) := self r
  have T := PermutationIndexGreedy.limit input (identity _ _)
  exact machine T (fits_of_computes T input)

theorem routes : ∃ M : Machine, ∀ h s,
    Outputs M (query h s).length (query h s) (answer h s) := by
  let X := (h : ℕ) × (Bool × Trial h)
  let u := fun x : X => query x.1 x.2
  let r := fun x => (u x).length
  have input : Fits r u := self r
  let tail := fun x : X => x.2.1 :: List.ofFn x.2.2
  have N := WordAlgorithmPair.head (a := fun x : X => x.1) (v := tail) input
  have T := WordAlgorithmPair.tail (a := fun x : X => x.1) (v := tail) input
  have B : Bit r u (fun x : X => x.2.1) := HonestImplementationPeek.at_head input T
  have V := PermutationIndexRoute.select (s := fun x : X => x.2.2) input N B
    (drop input T (number input 1))
  obtain ⟨M,exec⟩ := machine V (fits_of_computes V input)
  exact ⟨M,fun h s => exec ⟨h,s⟩⟩

theorem build : Nonempty Arithmetic := by
  obtain ⟨M,ok⟩ := limits
  obtain ⟨N,correct⟩ := routes
  exact ⟨⟨M,N,ok,correct⟩⟩

end OwfCommit.PermutationIndexMachines
