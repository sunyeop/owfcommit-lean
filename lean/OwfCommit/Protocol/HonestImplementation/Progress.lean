import OwfCommit.Protocol.HonestImplementation.Rules

/-! Two bits suffice to describe the observable status of an in-progress triangular node. An empty send cannot authorize the next job. -/
namespace OwfCommit.HonestImplementationProgress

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
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open HonestImplementationCases (Bit Some byTest defaultCase flag yes no)
open HonestImplementationPeek (single)
open HonestImplementationRow (row_unique tail_row)
open NativeHonestTree (Progress process NodeSpec exchanges)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def report {m k : ℕ} : Progress m k → Word
  | .complete _ => [true]
  | .send w => false :: w
  | .abort => [false]

def finish (b : Bool) (t : Transcript) : Word :=
  if t.isEmpty then [false,b]
  else if HonestImplementationPeek.get t 0 = ([b],[]) then [true] else [false]

def examine (n p : ℕ) (y : Bits (n+1)) (t : Transcript) : Word :=
  let a := HonestImplementationPeek.get t 0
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
    simp [process,report,advance,examine,HonestImplementationPeek.get,e]
  cases s with
  | cons => rfl
  | nil =>
    cases e : decodeRow (k+m) p w with
    | none => simp [process,e,report,advance,examine,HonestImplementationPeek.get]
    | some h =>
      rcases t with _|⟨⟨v,r⟩,t⟩
      · simp [process,e,report,advance,examine,finish,HonestImplementationPeek.get]
      rcases v with _|⟨b,(_|⟨c,cs⟩)⟩
      · simp [process,e,report,advance,examine,finish,HonestImplementationPeek.get]
      · cases r with
        | cons => simp [process,e,report,advance,examine,finish,HonestImplementationPeek.get]
        | nil =>
          by_cases hb : b = innerProduct (cons true h) y
          · cases v : process m k (p+1) (Fin.tail y) t <;>
              simp [process,e,hb,v,report,advance,examine,finish,HonestImplementationPeek.get]
          · simp [process,e,hb,report,advance,examine,finish,HonestImplementationPeek.get]
      · simp [process,e,report,advance,examine,finish,HonestImplementationPeek.get]

theorem examine_size (n p : ℕ) (y : Bits (n+1)) (t : Transcript) :
    (examine n p y t).length ≤ 2 := by
  unfold examine
  dsimp only
  split
  · cases decodeRow n p (HonestImplementationPeek.get t 0).2 with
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

end OwfCommit.HonestImplementationProgress
