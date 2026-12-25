import V19HonestProofHeaders
import V19Grid

/-! Exact projections of the common tape and the three subfields of each party's tape. -/
namespace OwfCommit.V19HonestProofSplit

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
open V19HonestProofEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open V19HonestProofHeaders (Widths Fields rebase)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem left_eq {a b : ℕ} (v : Bits (a+b)) :
    (List.ofFn v).take a = List.ofFn (splitTape a b v).1 := by
  rw [V19HashProofValid.parts]
  exact List.take_left' List.length_ofFn

theorem right_eq {a b : ℕ} (v : Bits (a+b)) :
    (List.ofFn v).drop a = List.ofFn (splitTape a b v).2 := by
  rw [V19HashProofValid.parts]
  exact List.drop_left' List.length_ofFn

theorem prefix_eq {a b : ℕ} (h : a ≤ b) (v : Bits b) :
    (List.ofFn v).take a = List.ofFn (V19Grid.prefixBits h v) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i l r
    simp [V19Grid.prefixBits_apply]

variable {X : Type} {r n a b s d : X → ℕ} {u : X → Word}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}

theorem split (input : Fits r u) (A : Computes r u (digits a))
    {v : ∀ x, Bits (a x + b x)} (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn (splitTape (a x) (b x) (v x)).1) ∧
    Computes r u (fun x => List.ofFn (splitTape (a x) (b x) (v x)).2) :=
  ⟨(take input V A).output (fun _ => left_eq _),(drop input V A).output (fun _ => right_eq _)⟩

theorem sender (input : Fits r u) (D : Widths r u S a b)
    {v : ∀ x, Bits ((S x).senderCoins (s x))} (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn ((S x).sigma (v x))) ∧
    Computes r u (fun x => List.ofFn ((S x).seed (v x))) ∧
    Computes r u (fun x => List.ofFn ((S x).senderTreeTape (v x))) := by
  obtain ⟨A,B⟩ := split (b := fun x => (S x).seedWidth + s x) (v := v) input D.root V
  exact ⟨A,split (b := s) input D.seed B⟩

theorem receiver (input : Fits r u) (D : Widths r u S a b)
    {v : ∀ x, Bits ((S x).receiverCoins (d x))} (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn ((S x).key (v x))) ∧
    Bit r u (fun x => (S x).branch (v x)) ∧
    Computes r u (fun x => List.ofFn ((S x).receiverTreeTape (v x))) := by
  obtain ⟨A,B⟩ := split (b := fun x => 1+d x) (v := v) input D.key V
  obtain ⟨C,E⟩ := split (b := d) input (number input 1) B
  refine ⟨A,C.output ?_,E⟩
  intro x
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

end OwfCommit.V19HonestProofSplit
