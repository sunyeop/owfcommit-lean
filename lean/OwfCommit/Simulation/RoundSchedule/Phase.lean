import OwfCommit.Simulation.RoundSchedule.Memory

/-! Compute the optional verifier phase directly from the control word and the
fixed draw. The first marker distinguishes an idle step from a genuine query. -/
namespace OwfCommit.RoundSchedulePhase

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

variable {P : BitProtocol} {J : Round}

def outgoing (D : Draw P J) (s : State J) :=
  if h : s.cursor < entries J.h then D.incoming ⟨s.cursor,h⟩ s.current else []

theorem control (D : Draw P J) (s : State J) :
    (command D s).phase =
      if s.cursor < entries J.h then
        if s.current.length < P.rounds J.n then
          some (.reply s.cursor s.current (outgoing D s)) else none
      else if s.cursor = entries J.h then
        if s.saved.stopped.isSome then none else some .challenge
      else if s.cursor = entries J.h + 1 then lastPhase D s.saved s.result
      else none := by
  unfold command outgoing
  split_ifs <;> rfl

variable {X : Type} {r a : X → ℕ} {u v : X → Word} {j : X → Round}
    {s : ∀ x, State (j x)} {D : ∀ x, Draw P (j x)}

abbrev Ready (r : X → ℕ) (u : X → Word) (p : X → Option Phase) :=
  Found r u (fun _ => phase) p

theorem reply {t : X → Transcript} (input : Fits r u) (I : Computes r u (digits a))
    (T : WordAlgorithmHistory.History r u t) (M : Computes r u v) :
    Ready r u (fun x => some (.reply (a x) (t x) (v x))) :=
  cat input (literal input [true,false,false])
    (cat input (cat input (VerifierQueryBinary.numberField input I)
      (VerifierQueryBinary.transcript input T)) (wrap input M))

theorem last (input : Fits r u) (S : Fields r u s) (G : Bit r u (fun x => (D x).guess))
    (V : Computes r u (fun x => (D x).message (s x).saved)) :
    Ready r u (fun x => lastPhase (D x) (s x).saved (s x).result) := by
  have Q := words input (RoundScheduleMemory.result input S) G
  have Y := cat input (literal input [true,true,false]) (wrap input V)
  apply (byBit input (present input S.result)
    (iteWord input Q Y (literal input [])) (literal input [true,true,true])).output
  intro x
  simp only [List.cons.injEq,and_true]
  cases (s x).result with
  | none => rfl
  | some b =>
    by_cases h : b = (D x).guess <;> simp only [lastPhase,Option.getD_some,
      Option.isSome_some,ite_true,h,ite_false] <;> rfl

theorem ready (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (j x).h))
    (L : Computes r u (digits fun x => P.rounds (j x).n))
    (G : Bit r u (fun x => (D x).guess))
    (M : Computes r u (fun x => outgoing (D x) (s x)))
    (V : Computes r u (fun x => (D x).message (s x).saved)) :
    Ready r u (fun x => (command (D x) (s x)).phase) := by
  have idle := literal input []
  have pending := natLt input (WordAlgorithmHistory.sizeOfTrace input S.current) L
  have edge := iteWord input pending (reply input S.cursor S.current M) idle
  have ask := byBit input (VerifierQueryHistory.hasStopped input S.saved)
    idle (literal input [true,false,true])
  have terminal := iteWord input (natEq input S.cursor (plus input N (number input 1)))
    (last (D := D) input S G V) idle
  apply (iteWord input (natLt input S.cursor N) edge
    (iteWord input (natEq input S.cursor N) ask terminal)).output
  intro x
  dsimp only
  rw [control]
  split_ifs <;> rfl

end
end OwfCommit.RoundSchedulePhase
