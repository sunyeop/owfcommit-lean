import V19HonestProofRules
import V19HonestProofOpeningGate

/-! A test vector for an entire copy, including both branches, padding and the rejection default. -/
namespace OwfCommit.V19HonestProofFormat

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute V19HonestProofGrid
open V19HonestProofMeasure (grid repeats measure exchanges)
open V19PublicKey V19IndexedWireHash
open V19RoutineProofSum (floor)
open NativeHonestTree (NodeSpec Shape)
open V19HonestProofDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open V19HonestProofNode (Node)
open V19HonestProofSpec (pick Spec row)
open V19HonestProofStamp (template)
open V19RoutineProofGather (gather)
open TreeOpeningCodec (unary firstEncode)
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
open V19HonestProofRegular (layer datum makeTop)
open V19HonestProofGuard (Blueprint)
open V19HonestProofCodec (Canonical)
open V19HonestProofRegular (copies copies_len multiplication)
open V19HonestProofBlueprint (selected)
open V19HonestProofCases (Some Bit byTest defaultCase bindFlag flag yes no)
open V19RoutineProofPredicate
open V19RoutineProofGather (same)
open V19RoutineProofSequence (Data chunk serial total)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
open V19Abort (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofSweep (Event sweep surround attach level Available)
open V19HonestProofPrograms (Calendar)
open V19HonestProofTraverse (Traversal Emit)
open V19HonestProofOrder (emit Supply)
open V19HonestProofPeek (single)
open V19RoutineProofHistory (History sizeOfTrace headPart tailPart)
open V19HonestProofSetup (Ready)
open V19HonestProofHeaders (Widths Fields)
open V19Abort (openingGate)
open V19CircuitProofTable (index)
open V19HonestProofRules (side size_flag phase_eq provide block)
open TwoPhaseCommitment.CopySetup (Header)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}
    {F : X → Shape}

local notation "G" => fun x => copyFormat (F x) (S x)

theorem phase_one (input : Fits r u) (D : Traversal r u F)
    (send : Bool) (W : Computes r u w) :
    Computes r u (fun x => (phaseRules ((G) x).first).map (side send (w x))) :=
  (V19HonestProofOrder.first (g := fun x => block send (w x)) input D
    (provide send W)).output (fun _ => (phase_eq ..).symm)

theorem phase_two (input : Fits r u) (D : Traversal r u F)
    (send : Bool) (W : Computes r u w) :
    Computes r u (fun x => (phaseRules ((G) x).second).map (side send (w x))) :=
  (V19HonestProofOrder.later (g := fun x => block send (w x)) input D
    (provide send W)).output (fun _ => (phase_eq ..).symm)

theorem opener (input : Fits r u) (D : Traversal r u F) (Z : Widths r u S a b)
    (send : Bool) (W : Computes r u w) :
    Computes r u (fun x => ((G) x).openerPrefix.map (side send (w x))) := by
  have L := phase_one (S := S) input D send W
  simp only [CopyFormat.openerPrefix,List.map_append]
  cases send
  · exact cat input L (cat input (size_flag input W Z.key) (size_flag input W (number input 1)))
  · exact cat input L (cat input (size_flag input W Z.root) (size_flag input W Z.out))

theorem empty_slots (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Computes r u (fun x => List.replicate (n x) (w x).isEmpty) := by
  have E := V19HonestProofPeek.if_empty input W
  apply (byBit input E (uniformBits input N true) (uniformBits input N false)).output
  intro x
  cases (w x).isEmpty <;> rfl

theorem continuation (input : Fits r u) (D : Traversal r u F) (Z : Widths r u S a b)
    (send : Bool) (W : Computes r u w) (go : Bool) :
    Computes r u (fun x => (((G) x).remaining go).map (side send (w x))) := by
  have L := phase_two (S := S) input D send W
  have E := V19HonestProofPeek.if_empty input W
  have A := same input W (literal input [true])
  cases go
  · have B : Computes r u (digits fun x => ((G) x).secondRounds) :=
      numEq (len input L) (fun _ => by rw [List.length_map,V19Abort.phaseRules_length]; rfl)
    have R := empty_slots input W (plus input B (number input 1))
    simp only [CopyFormat.remaining,Bool.false_eq_true,ite_false,List.map_cons,List.map_replicate]
    cases send
    · exact cat input A R
    · exact cat input (size_flag input W (plus input Z.seed (number input 1))) R
  · simp only [CopyFormat.remaining,ite_true,List.map_cons,List.map_append]
    cases send
    · exact cat input (cat input A L) E
    · have size : Checks r u (fun x => n x+1 ≤ (w x).length) :=
        transfer (V19RoutineProofPredicate.not input (natLt input (len input W) Z.root))
          (fun _ => Nat.not_lt)
      exact cat input (cat input size L) (size_flag input W Z.root)

theorem choice (input : Fits r u) (D : Traversal r u F) (P : History r u t) :
    Bit r u (fun x => ((G) x).choseSecond (t x)) := by
  have B : Computes r u (digits fun x => ((G) x).firstRounds) :=
    numEq (len input (phase_one (S := S) input D true (literal input [])))
      (fun _ => by rw [List.length_map,V19Abort.phaseRules_length]; rfl)
  apply (V19HonestProofOpeningGate.phase input P (plus input B (number input 1))).output
  intro x
  exact congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr (by simp [CopyFormat.choseSecond]))

theorem mapped (input : Fits r u) (D : Traversal r u F) (Z : Widths r u S a b)
    (P : History r u t) (send : Bool) (W : Computes r u w) :
    Computes r u (fun x => (((G) x).rules (((G) x).choseSecond (t x))).map (side send (w x))) := by
  have R := continuation input D Z send W
  have tail := byBit input (choice (S := S) input D P) (R true) (R false)
  apply (cat input (opener input D Z send W) tail).output
  intro x
  dsimp only [CopyFormat.rules]
  rw [List.map_append]
  cases ((G) x).choseSecond (t x) <;> rfl

theorem lookup (l : ExchangeRules) (j : ℕ) (send : Bool) (w : Word) :
    single ((l.map (side send w)).drop j) = side send w (atExchange l j) := by
  rw [single,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_map,atExchange]
  cases l[j]? with
  | none => cases send <;> rfl
  | some => rfl

theorem atStep (input : Fits r u) (D : Traversal r u F) (Z : Widths r u S a b)
    (P : History r u t) (send : Bool) (W : Computes r u w) :
    Bit r u (fun x => side send (w x) (((G) x).next (t x))) :=
  (V19HonestProofPeek.at_head input
    (drop input (mapped input D Z P send W) (sizeOfTrace input P))).output
      (fun _ => congrArg (fun z => [z]) (lookup ..))

end

end OwfCommit.V19HonestProofFormat
