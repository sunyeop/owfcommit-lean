import OwfCommit.Simulation.RoundSchedule.Observe

/-! The controller stores an edge cursor, a table of saved transcripts, the
current exchange list and an optional challenge result. Each field can be
extracted from the same self-delimiting state word. -/
namespace OwfCommit.RoundScheduleMemory

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmScan (wrap project)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open WordAlgorithmFind (Found tag present recover)
open HonestImplementationCases (Bit byTest casesOf defaultCase flag)
open AdaptiveVerifierProgram (History request Program challengeBit)
open AdaptiveVerifierQuery (Phase Query)
open VerifierInputEndpoint (loaded observed)
open VerifierInputLoad (Description gatesOf)
open VerifierInputList (Commands)
open VerifierInputReport (save)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad bytes)
open RoundScheduleControl
open VerifierQueryWire (phase)
open VerifierQueryHistory (Stored)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SimulatorCoinsBits (width)
open GraphWire (frame)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

open RoundScheduleObserve (answer)
open RoundSchedule (draw schedule)

def encode {J : Round} (s : State J) : Word :=
  pack s.cursor (frame (VerifierQueryHistory.encode s.saved) ++
    (frame (record s.current) ++ tag answer s.result))

abbrev Memory {X : Type} (r : X → ℕ) (u : X → Word) {J : X → Round} (s : ∀ x, State (J x)) :=
  Computes r u (fun x => encode (s x))

structure Fields {X : Type} (r : X → ℕ) (u : X → Word) {J : X → Round} (s : ∀ x, State (J x)) :
    Prop where
  cursor : Computes r u (digits fun x => (s x).cursor)
  saved : Stored r u (fun x => (s x).saved)
  current : WordAlgorithmHistory.History r u (fun x => (s x).current)
  result : Found r u (fun _ => answer) (fun x => (s x).result)

variable {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    {s : ∀ x, State (J x)}

theorem fields (input : Fits r u) (S : Memory r u s) : Fields r u s := by
  let z := fun x => frame (record (s x).current) ++ tag answer (s x).result
  let y := fun x => frame (VerifierQueryHistory.encode (s x).saved) ++ z x
  have room : Fits r (pair (fun x => (s x).cursor) y) := fits_of_computes S input
  have I := S.seq (WordAlgorithmPair.head room)
  have B := S.seq (WordAlgorithmPair.tail room)
  obtain ⟨H,T⟩ := project (v := fun x => VerifierQueryHistory.encode (s x).saved)
    (w := z) input B
  obtain ⟨V,Q⟩ := project (v := fun x => record (s x).current)
    (w := fun x => tag answer (s x).result) input T
  exact ⟨I,H,V,Q⟩

theorem store (input : Fits r u) (S : Fields r u s) : Memory r u s :=
  WordAlgorithmPair.mk input S.cursor
    (cat input (wrap input S.saved) (cat input (wrap input S.current) S.result))

theorem initial (input : Fits r u)
    (N : Computes r u (digits fun x => entries (J x).h)) :
    Memory r u (fun x => start (J x)) :=
  store input ⟨number input 0,VerifierQueryHistory.start input N,
    WordAlgorithmHistory.empty input,literal input []⟩

theorem result (input : Fits r u) (S : Fields r u s) :
    Bit r u (fun x => (s x).result.getD false) := by
  apply (HonestImplementationPeek.at_head input (drop input S.result (number input 1))).output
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
end OwfCommit.RoundScheduleMemory
