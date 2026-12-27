import OwfCommit.Simulation.RoundSchedule.Update
import OwfCommit.Simulation.QueryCompiler.Draw

/-! One uniform computation selects the next gate list from a saved state.
The update routine uses that same phase and the actual padded outcome. -/
namespace OwfCommit.RoundScheduleStep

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

open RoundScheduleMemory (encode Fields Memory fields store)
open RoundScheduleObserve (answer)
open RoundSchedule (draw schedule)

open RoundSchedulePhase (Ready outgoing)
open VerifierQueryDraw (Available)
open HonestImplementationWire (Implementation)

variable {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    {s : ∀ x, State (J x)} {P : BitProtocol} {D : ∀ x, Draw P (J x)}

theorem outgoing_word (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => RoundInput.input (J x)))
    (T : Available r u D) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h)) :
    Computes r u (fun x => outgoing (D x) (s x)) := by
  apply branch input (natLt input S.cursor N)
  · let p := Subtype.val (p := fun x => (s x).cursor < entries (J x).h)
    let i := fun y => (⟨(s (p y)).cursor,y.property⟩ : Fin (entries (J (p y)).h))
    apply (VerifierQueryDraw.incoming (i := i) (t := fun y => (s (p y)).current)
      E (input.restrict p) (scale.restrict p) (R.restrict p) (T.restrict p)
      (S.cursor.restrict p) (S.current.restrict p)).output
    intro y
    simp only [outgoing,p,dite_eq_left y.property,i]
  · let p := Subtype.val (p := fun x => ¬(s x).cursor < entries (J x).h)
    apply (literal (input.restrict p) []).output
    intro y
    simp only [outgoing,dite_eq_right y.property]

theorem prepare (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => RoundInput.input (J x)))
    (T : Available r u D) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n)) :
    Computes r u (fun x => outgoing (D x) (s x)) ∧
    Ready r u (fun x => (command (D x) (s x)).phase) := by
  have B := fields input S
  have M := outgoing_word E input scale R T B N
  have V := VerifierQueryDraw.message (hist := fun x => (s x).saved) E input scale R T B.saved
  exact ⟨M,RoundSchedulePhase.ready (D := D) input B N L T.guess M V⟩

theorem step (A : Program) (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => RoundInput.input (J x)))
    (T : Available r u D) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    {z : ∀ x, Bits (slot A (J x))} (Z : Computes r u (fun x => List.ofFn (z x))) :
    Memory r u (fun x => next A (D x) (s x) (z x)) := by
  obtain ⟨M,H⟩ := prepare E input scale R T S N L
  have O := RoundScheduleObserve.observe A (J := J) (H := fun x => (s x).saved)
    (ph := fun x => (command (D x) (s x)).phase) (z := z)
    input scale R (fields input S).saved H Z
  exact RoundScheduleUpdate.move (D := D) input S N L M O

theorem gates (A : Program) (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => RoundInput.input (J x)))
    (T : Available r u D) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n)) :
    Commands r u (fun x => gatesOf
      (selected (J := J x) A (s x).saved (command (D x) (s x)).phase)) :=
  RoundScheduleObserve.gates A (J := J) (H := fun x => (s x).saved)
    (ph := fun x => (command (D x) (s x)).phase)
    input scale R (fields input S).saved (prepare E input scale R T S N L).2

end
end OwfCommit.RoundScheduleStep
