import OwfCommit.Machines.WordAlgorithms.History

/-! Stateful counted loops that retain their initial input. Only the reachable accumulator sizes require a bound. -/
namespace OwfCommit.WordAlgorithmFold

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
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {f : X → ℕ → Word}

def stage (u : X → Word) (f : X → ℕ → Word) (x : X) (j : ℕ) :=
  pack j (joinWords (u x) (f x j))

abbrev cell (u : X → Word) (n : X → ℕ) (f : X → ℕ → Word) :=
  fun i : Range n => stage u f i.1 i.2.val

abbrev state (n : X → ℕ) (f : X → ℕ → Word) := fun i : Range n => f i.1 i.2.val

theorem fold (input : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u (fun x => f x 0)) (bound : Fits (source n r) (state n f))
    (step : ∀ (_h : Fits (source n r) (cell u n f)),
      Computes (source n r) (cell u n f) (fun i => u i.1) →
      Computes (source n r) (cell u n f) (digits (fun i => i.2.val)) →
      Computes (source n r) (cell u n f) (state n f) →
      Computes (source n r) (cell u n f) (fun i => f i.1 (i.2.val+1))) :
    Computes r u (fun x => f x (n x)) := by
  have initStep : Computes r u (fun x => stage u f x 0) :=
    WordAlgorithmPair.mk input (number input 0) (join input (identity _ u) Z)
  have h := joinBound (Poly.restrict input (fun i : Range n => i.1)) bound
  have prev := WordAlgorithmPair.bounded (within (size input N)) h
  have J := WordAlgorithmPair.head prev
  have data := WordAlgorithmPair.tail prev
  obtain ⟨A,B⟩ := WordAlgorithmSlice.split h
  have U := data.seq A
  have F := data.seq B
  have next := step prev U J F
  have go : Advances r n (stage u f) :=
    WordAlgorithmPair.mk prev (plus prev J (number prev 1)) (join prev U next)
  have result := WordAlgorithmLoop.iterate (state := stage u f) input initStep N go
  have W : Fits r (pair n (fun x => joinWords (u x) (f x (n x)))) := fits_of_computes result input
  have K := result.seq (WordAlgorithmPair.tail W)
  exact K.seq (WordAlgorithmSlice.split (u := u) (v := fun x => f x (n x))
    (fits_of_computes K input)).2

end OwfCommit.WordAlgorithmFold
