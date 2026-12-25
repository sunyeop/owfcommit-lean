import V19RoutineProofHistory

/-! Stateful counted loops that retain their initial input. Only the reachable accumulator sizes require a bound. -/
namespace OwfCommit.V19RoutineProofFold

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
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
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
    V19RoutineProofPair.mk input (number input 0) (join input (identity _ u) Z)
  have h := joinBound (Poly.restrict input (fun i : Range n => i.1)) bound
  have prev := V19RoutineProofPair.bounded (within (size input N)) h
  have J := V19RoutineProofPair.head prev
  have data := V19RoutineProofPair.tail prev
  obtain ⟨A,B⟩ := V19RoutineProofSlice.split h
  have U := data.seq A
  have F := data.seq B
  have next := step prev U J F
  have go : Advances r n (stage u f) :=
    V19RoutineProofPair.mk prev (plus prev J (number prev 1)) (join prev U next)
  have result := V19RoutineProofLoop.iterate (state := stage u f) input initStep N go
  have W : Fits r (pair n (fun x => joinWords (u x) (f x (n x)))) := fits_of_computes result input
  have K := result.seq (V19RoutineProofPair.tail W)
  exact K.seq (V19RoutineProofSlice.split (u := u) (v := fun x => f x (n x))
    (fits_of_computes K input)).2

end OwfCommit.V19RoutineProofFold
