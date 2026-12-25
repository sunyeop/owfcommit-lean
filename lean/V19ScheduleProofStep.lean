import V19ScheduleProofUpdate
import V19QueryProofDraw

/-! One uniform computation selects the next gate list from a saved state.
The update routine uses that same phase and the actual padded outcome. -/
namespace OwfCommit.V19ScheduleProofStep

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

open V19ScheduleProofMemory (encode Fields Memory fields store)
open V19ScheduleProofObserve (answer)
open V19ScheduleProofSchedule (draw schedule)

open V19ScheduleProofPhase (Ready outgoing)
open V19QueryProofDraw (Available)
open V19HonestProofWire (Implementation)

variable {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    {s : ∀ x, State (J x)} {P : BitProtocol} {D : ∀ x, Draw P (J x)}

theorem outgoing_word (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (T : Available r u D) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h)) :
    Computes r u (fun x => outgoing (D x) (s x)) := by
  apply branch input (natLt input S.cursor N)
  · let p := Subtype.val (p := fun x => (s x).cursor < entries (J x).h)
    let i := fun y => (⟨(s (p y)).cursor,y.property⟩ : Fin (entries (J (p y)).h))
    apply (V19QueryProofDraw.incoming (i := i) (t := fun y => (s (p y)).current)
      E (input.restrict p) (scale.restrict p) (R.restrict p) (T.restrict p)
      (S.cursor.restrict p) (S.current.restrict p)).output
    intro y
    simp only [outgoing,p,dite_eq_left y.property,i]
  · let p := Subtype.val (p := fun x => ¬(s x).cursor < entries (J x).h)
    apply (literal (input.restrict p) []).output
    intro y
    simp only [outgoing,dite_eq_right y.property]

theorem prepare (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (T : Available r u D) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n)) :
    Computes r u (fun x => outgoing (D x) (s x)) ∧
    Ready r u (fun x => (command (D x) (s x)).phase) := by
  have B := fields input S
  have M := outgoing_word E input scale R T B N
  have V := V19QueryProofDraw.message (hist := fun x => (s x).saved) E input scale R T B.saved
  exact ⟨M,V19ScheduleProofPhase.ready (D := D) input B N L T.guess M V⟩

theorem step (A : Program) (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (T : Available r u D) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    {z : ∀ x, Bits (slot A (J x))} (Z : Computes r u (fun x => List.ofFn (z x))) :
    Memory r u (fun x => next A (D x) (s x) (z x)) := by
  obtain ⟨M,H⟩ := prepare E input scale R T S N L
  have O := V19ScheduleProofObserve.observe A (J := J) (H := fun x => (s x).saved)
    (ph := fun x => (command (D x) (s x)).phase) (z := z)
    input scale R (fields input S).saved H Z
  exact V19ScheduleProofUpdate.move (D := D) input S N L M O

theorem gates (A : Program) (E : Implementation P) (input : Fits r u)
    (scale : Poly r (fun x => (J x).size)) (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (T : Available r u D) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n)) :
    Commands r u (fun x => gatesOf
      (selected (J := J x) A (s x).saved (command (D x) (s x)).phase)) :=
  V19ScheduleProofObserve.gates A (J := J) (H := fun x => (s x).saved)
    (ph := fun x => (command (D x) (s x)).phase)
    input scale R (fields input S).saved (prepare E input scale R T S N L).2

end
end OwfCommit.V19ScheduleProofStep
