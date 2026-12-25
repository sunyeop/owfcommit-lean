import V19HonestProofRules

/-! Two bits suffice to describe the observable status of an in-progress triangular node. An empty send cannot authorize the next job. -/
namespace OwfCommit.V19HonestProofProgress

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
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19HonestProofCases (Bit Some byTest defaultCase flag yes no)
open V19HonestProofPeek (single)
open V19HonestProofRow (row_unique tail_row)
open NativeHonestTree (Progress process NodeSpec exchanges)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def report {m k : ℕ} : Progress m k → Word
  | .complete _ => [true]
  | .send w => false :: w
  | .abort => [false]

def finish (b : Bool) (t : Transcript) : Word :=
  if t.isEmpty then [false,b]
  else if V19HonestProofPeek.get t 0 = ([b],[]) then [true] else [false]

def examine (n p : ℕ) (y : Bits (n+1)) (t : Transcript) : Word :=
  let a := V19HonestProofPeek.get t 0
  if a.1.isEmpty then
    ((decodeRow n p a.2).map fun h => finish (innerProduct (cons true h) y) (t.drop 1)).getD [false]
  else [false]

def advance (v rest : Word) := if v = [true] then rest else v

theorem step (m k p : ℕ) (y : Bits (k+m+1)) (t : Transcript) :
    report (process (m+1) k p y t) =
      advance (examine (k+m) p y t)
        (report (process m k (p+1) (Fin.tail y) (t.drop 2))) := by
  rcases t with _|⟨⟨s,w⟩,t⟩
  · have e : decodeRow (k+m) p [] = none := by simp [decodeRow]
    simp [process,report,advance,examine,V19HonestProofPeek.get,e]
  cases s with
  | cons => rfl
  | nil =>
    cases e : decodeRow (k+m) p w with
    | none => simp [process,e,report,advance,examine,V19HonestProofPeek.get]
    | some h =>
      rcases t with _|⟨⟨v,r⟩,t⟩
      · simp [process,e,report,advance,examine,finish,V19HonestProofPeek.get]
      rcases v with _|⟨b,(_|⟨c,cs⟩)⟩
      · simp [process,e,report,advance,examine,finish,V19HonestProofPeek.get]
      · cases r with
        | cons => simp [process,e,report,advance,examine,finish,V19HonestProofPeek.get]
        | nil =>
          by_cases hb : b = innerProduct (cons true h) y
          · cases v : process m k (p+1) (Fin.tail y) t <;>
              simp [process,e,hb,v,report,advance,examine,finish,V19HonestProofPeek.get]
          · simp [process,e,hb,report,advance,examine,finish,V19HonestProofPeek.get]
      · simp [process,e,report,advance,examine,finish,V19HonestProofPeek.get]

theorem examine_size (n p : ℕ) (y : Bits (n+1)) (t : Transcript) :
    (examine n p y t).length ≤ 2 := by
  unfold examine
  dsimp only
  split
  · cases decodeRow n p (V19HonestProofPeek.get t 0).2 with
    | none => simp
    | some h =>
      simp only [Option.map_some,Option.getD_some,finish]
      split
      · simp
      · split <;> simp
  · decide

theorem small (m k p : ℕ) (y : Bits (k+m)) (t : Transcript) :
    (report (process m k p y t)).length ≤ 2 := by
  induction m generalizing p t with
  | zero => cases t <;> simp [process,report]
  | succ m ih =>
    rw [step,advance]
    split
    · exact ih _ _ _
    · exact examine_size ..

end OwfCommit.V19HonestProofProgress
