import OwfCommit.Simulation.RoundSchedule.Phase

/-! Update a replay word after observing one slot. A missing report stores the
incoming message and the exact partial transcript. A successful empty message
is still appended to the current transcript. -/
namespace OwfCommit.RoundScheduleUpdate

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

variable {X : Type} {r : X → ℕ} {u m : X → Word} {J : X → Round}
    {i : ∀ x, Fin (entries (J x).h)} {s : ∀ x, State (J x)}
    {o : X → Report} {P : BitProtocol} {D : ∀ x, Draw P (J x)}

theorem receiveWord (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (I : Computes r u (digits fun x => (i x).val)) (M : Computes r u m)
    (O : Computes r u (fun x => save (o x))) :
    Memory r u (fun x => receive (J := J x) (i x) (s x).saved (s x).current (m x) (o x)) := by
  have saved := VerifierQueryHistory.advanceAbort (i := i) input S.saved I S.current M
  have no : Memory r u (fun x =>
      (⟨entries (J x).h,(s x).saved.advance (i x) ((s x).current,some (m x)),[],none⟩ : State (J x))) :=
    store input ⟨N,saved,WordAlgorithmHistory.empty input,literal input []⟩
  have msg := (WordAlgorithmScan.read input O).1
  have cur := WordAlgorithmHistory.concat input S.current
    (WordAlgorithmHistory.singleton input M msg)
  have yes : Memory r u (fun x =>
      (⟨(i x).val,(s x).saved,(s x).current ++ [(m x,WordAlgorithmFrame.value (save (o x)))],none⟩ :
        State (J x))) := store input ⟨I,S.saved,cur,literal input []⟩
  apply (byBit input (RoundScheduleObserve.valid input O) yes no).output
  intro x
  dsimp only
  rcases o x with _ | ⟨v,c⟩
  · rfl
  · simp only [save,WordAlgorithmScan.left,receive,Option.isSome_some,ite_true]

theorem active (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    (M : Computes r u (fun x => RoundSchedulePhase.outgoing (D x) (s x)))
    (O : Computes r u (fun x => save (o x)))
    (h : ∀ x, (s x).cursor < entries (J x).h) :
    Memory r u (fun x => (command (D x) (s x)).next (o x)) := by
  let k := fun x => (⟨(s x).cursor,h x⟩ : Fin (entries (J x).h))
  have B := VerifierQueryHistory.advanceOk (i := k) input S.saved S.cursor S.current
  have done : Memory r u (fun x =>
      (⟨(s x).cursor+1,(s x).saved.advance (k x) ((s x).current,none),[],none⟩ : State (J x))) :=
    store input ⟨plus input S.cursor (number input 1),B,WordAlgorithmHistory.empty input,literal input []⟩
  have more := receiveWord (i := k) (s := s) (o := o) input S N S.cursor M O
  have pending := natLt input (WordAlgorithmHistory.sizeOfTrace input S.current) L
  apply (iteWord input pending more done).output
  intro x
  simp only [command,dite_eq_left (h x),RoundSchedulePhase.outgoing,k]
  split <;> rfl

theorem inactive (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (O : Computes r u (fun x => save (o x)))
    (h : ∀ x, ¬(s x).cursor < entries (J x).h) :
    Memory r u (fun x => (command (D x) (s x)).next (o x)) := by
  have hi := plus input N (number input 1)
  have ask : Memory r u (fun x =>
      (⟨entries (J x).h+1,(s x).saved,[],challengeBit (o x)⟩ : State (J x))) :=
    store input ⟨hi,S.saved,WordAlgorithmHistory.empty input,
      RoundScheduleObserve.challenge input O⟩
  have close : Memory r u (fun x =>
      (⟨entries (J x).h+2,(s x).saved,[],(s x).result⟩ : State (J x))) :=
    store input ⟨plus input N (number input 2),S.saved,WordAlgorithmHistory.empty input,S.result⟩
  apply (iteWord input (natEq input S.cursor N) ask
    (iteWord input (natEq input S.cursor hi) close (store input S))).output
  intro x
  simp only [command,dite_eq_right (h x)]
  split_ifs <;> rfl

theorem move (input : Fits r u) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    (M : Computes r u (fun x => RoundSchedulePhase.outgoing (D x) (s x)))
    (O : Computes r u (fun x => save (o x))) :
    Memory r u (fun x => (command (D x) (s x)).next (o x)) := by
  have T := fields input S
  apply branch input (natLt input T.cursor N)
  · let p := Subtype.val (p := fun x => (s x).cursor < entries (J x).h)
    have h := input.restrict p
    exact active (D := fun y => D (p y)) (s := fun y => s (p y)) (o := fun y => o (p y))
      h (fields h (S.restrict p)) (N.restrict p) (L.restrict p) (M.restrict p) (O.restrict p)
      (fun y => y.property)
  · let p := Subtype.val (p := fun x => ¬(s x).cursor < entries (J x).h)
    have h := input.restrict p
    exact inactive (D := fun y => D (p y)) (s := fun y => s (p y)) (o := fun y => o (p y))
      h (fields h (S.restrict p)) (N.restrict p) (O.restrict p) (fun y => y.property)

end
end OwfCommit.RoundScheduleUpdate
