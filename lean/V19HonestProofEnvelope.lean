import V19HonestProofPeek

/-! Complete success criteria for the fixed-format public header. A missing exchange cannot be confused with an empty word. -/
namespace OwfCommit.V19HonestProofEnvelope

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
open V19HonestProofCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open V19HonestProofPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local notation "atPair" => V19HonestProofPeek.get

variable {H : Primitives} {n a : ℕ} (S : CopySetup H n) (t : Transcript)

def frontOk (S : CopySetup H n) (l : Transcript) :=
  decide (0 < l.length) && decide ((atPair l 0).1.length = n+1) &&
    decide ((atPair l 0).2.length = S.keyWidth)

def headOk (S : CopySetup H n) (l : Transcript) :=
  frontOk S l && decide (1 < l.length) &&
    decide ((atPair l 1).1.length = S.outputWidth) && decide ((atPair l 1).2.length = 1)

theorem key_flag (a : ℕ) :
    (S.maskKey (r₁ := a) t).isSome = frontOk S (t.drop a) := by
  unfold CopySetup.maskKey
  cases t.drop a with
  | nil => rfl
  | cons e l =>
    obtain ⟨m,k⟩ := e
    by_cases hm : m.length = n+1 <;> by_cases hk : k.length = S.keyWidth <;>
      simp [frontOk,V19HonestProofPeek.get,decodeBits,hm,hk]

theorem key_read {m : Bits (n+1)} {k : Bits S.keyWidth}
    (ok : S.maskKey (r₁ := a) t = some (m,k)) :
    (atPair (t.drop a) 0).1 = List.ofFn m ∧ (atPair (t.drop a) 0).2 = List.ofFn k := by
  rw [CopySetup.maskKey] at ok
  cases e : t.drop a with
  | nil => simp [e] at ok
  | cons b l =>
    obtain ⟨v,w⟩ := b
    rw [e] at ok
    obtain ⟨i,hi,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨j,hj,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨CopySetup.decodeBits_word hi,CopySetup.decodeBits_word hj⟩

theorem header_flag (a : ℕ) :
    (S.parseHeader (r₁ := a) t).isSome = headOk S (t.drop a) := by
  rw [CopySetup.parseHeader]
  rcases t.drop a with _|⟨⟨m,k⟩,(_|⟨⟨y,(_|⟨b,(_|⟨c,cs⟩)⟩)⟩,l⟩)⟩
  · rfl
  · simp [headOk]
  · simp [headOk,V19HonestProofPeek.get]
  · by_cases hm : m.length = n+1 <;> by_cases hk : k.length = S.keyWidth <;>
      by_cases hy : y.length = S.outputWidth <;>
      simp [frontOk,headOk,V19HonestProofPeek.get,decodeBits,hm,hk,hy]
  · simp [headOk,V19HonestProofPeek.get]

theorem header_read {h : Header n S.keyWidth} (ok : S.parseHeader (r₁ := a) t = some h) :
    (atPair (t.drop a) 0).1 = List.ofFn h.mask ∧ (atPair (t.drop a) 0).2 = List.ofFn h.key ∧
    (atPair (t.drop a) 1).1 = h.hash ∧ single (atPair (t.drop a) 1).2 = h.second := by
  rw [CopySetup.parseHeader] at ok
  generalize t.drop a = u at ok ⊢
  rcases u with _|⟨⟨m,k⟩,(_|⟨⟨y,(_|⟨b,(_|⟨c,cs⟩)⟩)⟩,l⟩)⟩ <;> try contradiction
  obtain ⟨i,hi,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨j,hj,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · obtain rfl := Option.some.inj ok
    exact ⟨CopySetup.decodeBits_word hi,CopySetup.decodeBits_word hj,rfl,rfl⟩
  · contradiction

end OwfCommit.V19HonestProofEnvelope
