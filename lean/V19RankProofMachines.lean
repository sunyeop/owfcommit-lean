import V19RankProofRoute
import V19HonestProofPeek

/-! Two fixed machines produce the comparison operand and the selected permutation table. Their clocks are indexed by physical input length. -/
namespace OwfCommit.V19RankProofMachines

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
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19RoutineProofSequence (Data serial total serial_size total_ofFn)
open V19HonestProofJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open V19RankProofDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
open V19RankProofReduce (shrink)
open V19HonestProofCases (Bit)
open V19RankProofTable (tableOf perm bump digit)
open V19UniformWordMachine (Machine)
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
  have T := V19RankProofGreedy.limit input (identity _ _)
  exact machine T (fits_of_computes T input)

theorem routes : ∃ M : Machine, ∀ h s,
    Outputs M (query h s).length (query h s) (answer h s) := by
  let X := (h : ℕ) × (Bool × Trial h)
  let u := fun x : X => query x.1 x.2
  let r := fun x => (u x).length
  have input : Fits r u := self r
  let tail := fun x : X => x.2.1 :: List.ofFn x.2.2
  have N := V19RoutineProofPair.head (a := fun x : X => x.1) (v := tail) input
  have T := V19RoutineProofPair.tail (a := fun x : X => x.1) (v := tail) input
  have B : Bit r u (fun x : X => x.2.1) := V19HonestProofPeek.at_head input T
  have V := V19RankProofRoute.select (s := fun x : X => x.2.2) input N B
    (drop input T (number input 1))
  obtain ⟨M,exec⟩ := machine V (fits_of_computes V input)
  exact ⟨M,fun h s => exec ⟨h,s⟩⟩

theorem build : Nonempty Arithmetic := by
  obtain ⟨M,ok⟩ := limits
  obtain ⟨N,correct⟩ := routes
  exact ⟨⟨M,N,ok,correct⟩⟩

end OwfCommit.V19RankProofMachines
