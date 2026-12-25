import V19ScheduleProofPhase

/-! Update a replay word after observing one slot. A missing report stores the
incoming message and the exact partial transcript. A successful empty message
is still appended to the current transcript. -/
namespace OwfCommit.V19ScheduleProofUpdate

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

variable {X : Type} {r : X → ℕ} {u m : X → Word} {J : X → Round}
    {i : ∀ x, Fin (entries (J x).h)} {s : ∀ x, State (J x)}
    {o : X → Report} {P : BitProtocol} {D : ∀ x, Draw P (J x)}

theorem receiveWord (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (I : Computes r u (digits fun x => (i x).val)) (M : Computes r u m)
    (O : Computes r u (fun x => save (o x))) :
    Memory r u (fun x => receive (J := J x) (i x) (s x).saved (s x).current (m x) (o x)) := by
  have saved := V19QueryProofHistory.advanceAbort (i := i) input S.saved I S.current M
  have no : Memory r u (fun x =>
      (⟨entries (J x).h,(s x).saved.advance (i x) ((s x).current,some (m x)),[],none⟩ : State (J x))) :=
    store input ⟨N,saved,V19RoutineProofHistory.empty input,literal input []⟩
  have msg := (V19RoutineProofScan.read input O).1
  have cur := V19RoutineProofHistory.concat input S.current
    (V19RoutineProofHistory.singleton input M msg)
  have yes : Memory r u (fun x =>
      (⟨(i x).val,(s x).saved,(s x).current ++ [(m x,V19RoutineProofFrame.value (save (o x)))],none⟩ :
        State (J x))) := store input ⟨I,S.saved,cur,literal input []⟩
  apply (byBit input (V19ScheduleProofObserve.valid input O) yes no).output
  intro x
  dsimp only
  rcases o x with _ | ⟨v,c⟩
  · rfl
  · simp only [save,V19RoutineProofScan.left,receive,Option.isSome_some,ite_true]

theorem active (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    (M : Computes r u (fun x => V19ScheduleProofPhase.outgoing (D x) (s x)))
    (O : Computes r u (fun x => save (o x)))
    (h : ∀ x, (s x).cursor < entries (J x).h) :
    Memory r u (fun x => (command (D x) (s x)).next (o x)) := by
  let k := fun x => (⟨(s x).cursor,h x⟩ : Fin (entries (J x).h))
  have B := V19QueryProofHistory.advanceOk (i := k) input S.saved S.cursor S.current
  have done : Memory r u (fun x =>
      (⟨(s x).cursor+1,(s x).saved.advance (k x) ((s x).current,none),[],none⟩ : State (J x))) :=
    store input ⟨plus input S.cursor (number input 1),B,V19RoutineProofHistory.empty input,literal input []⟩
  have more := receiveWord (i := k) (s := s) (o := o) input S N S.cursor M O
  have pending := natLt input (V19RoutineProofHistory.sizeOfTrace input S.current) L
  apply (iteWord input pending more done).output
  intro x
  simp only [command,dite_eq_left (h x),V19ScheduleProofPhase.outgoing,k]
  split <;> rfl

theorem inactive (input : Fits r u) (S : Fields r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (O : Computes r u (fun x => save (o x)))
    (h : ∀ x, ¬(s x).cursor < entries (J x).h) :
    Memory r u (fun x => (command (D x) (s x)).next (o x)) := by
  have hi := plus input N (number input 1)
  have ask : Memory r u (fun x =>
      (⟨entries (J x).h+1,(s x).saved,[],challengeBit (o x)⟩ : State (J x))) :=
    store input ⟨hi,S.saved,V19RoutineProofHistory.empty input,
      V19ScheduleProofObserve.challenge input O⟩
  have close : Memory r u (fun x =>
      (⟨entries (J x).h+2,(s x).saved,[],(s x).result⟩ : State (J x))) :=
    store input ⟨plus input N (number input 2),S.saved,V19RoutineProofHistory.empty input,S.result⟩
  apply (iteWord input (natEq input S.cursor N) ask
    (iteWord input (natEq input S.cursor hi) close (store input S))).output
  intro x
  simp only [command,dite_eq_right (h x)]
  split_ifs <;> rfl

theorem move (input : Fits r u) (S : Memory r u s)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    (M : Computes r u (fun x => V19ScheduleProofPhase.outgoing (D x) (s x)))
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
end OwfCommit.V19ScheduleProofUpdate

