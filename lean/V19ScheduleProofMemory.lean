import V19ScheduleProofObserve

/-! The controller stores an edge cursor, a table of saved transcripts, the
current exchange list and an optional challenge result. Each field can be
extracted from the same self-delimiting state word. -/
namespace OwfCommit.V19ScheduleProofMemory

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofScan (wrap project)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19RoutineProofFind (Found tag present recover)
open V19HonestProofCases (Bit byTest casesOf defaultCase flag)
open V19AdaptiveVerifierProgram (History request Program challengeBit)
open V19AdaptiveVerifierQuery (Phase Query)
open V19DecodeProofEndpoint (loaded observed)
open V19DecodeProofLoad (Description gatesOf)
open V19DecodeProofList (Commands)
open V19DecodeProofReport (save)
open V19FiniteGateSet (basis)
open V19ScheduleProofPlan (Plan pad bytes)
open V19ScheduleProofControl
open V19QueryProofWire (phase)
open V19QueryProofHistory (Stored)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19DrawProofBits (width)
open GraphWire (frame)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

open V19ScheduleProofObserve (answer)
open V19ScheduleProofSchedule (draw schedule)

def encode {J : Round} (s : State J) : Word :=
  pack s.cursor (frame (V19QueryProofHistory.encode s.saved) ++
    (frame (record s.current) ++ tag answer s.result))

abbrev Memory {X : Type} (r : X → ℕ) (u : X → Word) {J : X → Round} (s : ∀ x, State (J x)) :=
  Computes r u (fun x => encode (s x))

structure Fields {X : Type} (r : X → ℕ) (u : X → Word) {J : X → Round} (s : ∀ x, State (J x)) :
    Prop where
  cursor : Computes r u (digits fun x => (s x).cursor)
  saved : Stored r u (fun x => (s x).saved)
  current : V19RoutineProofHistory.History r u (fun x => (s x).current)
  result : Found r u (fun _ => answer) (fun x => (s x).result)

variable {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    {s : ∀ x, State (J x)}

theorem fields (input : Fits r u) (S : Memory r u s) : Fields r u s := by
  let z := fun x => frame (record (s x).current) ++ tag answer (s x).result
  let y := fun x => frame (V19QueryProofHistory.encode (s x).saved) ++ z x
  have room : Fits r (pair (fun x => (s x).cursor) y) := fits_of_computes S input
  have I := S.seq (V19RoutineProofPair.head room)
  have B := S.seq (V19RoutineProofPair.tail room)
  obtain ⟨H,T⟩ := project (v := fun x => V19QueryProofHistory.encode (s x).saved)
    (w := z) input B
  obtain ⟨V,Q⟩ := project (v := fun x => record (s x).current)
    (w := fun x => tag answer (s x).result) input T
  exact ⟨I,H,V,Q⟩

theorem store (input : Fits r u) (S : Fields r u s) : Memory r u s :=
  V19RoutineProofPair.mk input S.cursor
    (cat input (wrap input S.saved) (cat input (wrap input S.current) S.result))

theorem initial (input : Fits r u)
    (N : Computes r u (digits fun x => entries (J x).h)) :
    Memory r u (fun x => start (J x)) :=
  store input ⟨number input 0,V19QueryProofHistory.start input N,
    V19RoutineProofHistory.empty input,literal input []⟩

theorem result (input : Fits r u) (S : Fields r u s) :
    Bit r u (fun x => (s x).result.getD false) := by
  apply (V19HonestProofPeek.at_head input (drop input S.result (number input 1))).output
  intro x
  dsimp only
  cases (s x).result <;> rfl

theorem accept {P : BitProtocol} {D : ∀ x, Draw P (J x)} (input : Fits r u)
    (S : Memory r u s) (G : Bit r u (fun x => (D x).guess)) :
    Bit r u (fun x => success (D x) (s x)) := by
  apply (words input (result input (fields input S)) G).output
  intro x
  simp [success]

end
end OwfCommit.V19ScheduleProofMemory

