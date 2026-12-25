import V19DrawProofInit
import V19SelectProofCommands

/-! Generate the physical initialization word by uniform finite programs.
Both wire offsets and header bits may depend on the public input. -/
namespace OwfCommit.V19DrawProofInitCommands

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19HonestProofBits (len)
open V19RoutineProofPredicate (natLt iteWord)
open V19RoutineProofList (concatenate)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep)
open V19DecodeProofList (Commands)
open V19SelectProofCommands (one flat)
open V19DrawProofInitWord (write draw putX putH)
open V19DrawProofInit (init)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Type} {r q b c : X → ℕ} {u header : X → Word}

theorem pulseX (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b)) :
    Commands r u (fun x => (putX (q x) (b x)).map rawStep) := by
  have S := one input (V19SelectProofCommands.x input (f := fun _ => false) (literal input [false]) B)
  have Z : Commands r u (fun _ => []) := literal input [false]
  apply (iteWord input (natLt input B Q) S Z).output
  intro x
  by_cases h : b x < q x <;> simp only [h,putX,dite_true,dite_false,ite_true,ite_false] <;> rfl

theorem pulseH (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b)) :
    Commands r u (fun x => (putH (q x) (b x)).map rawStep) := by
  have S := one input (V19SelectProofCommands.h input (f := fun _ => false) (literal input [false]) B)
  have Z : Commands r u (fun _ => []) := literal input [false]
  apply (iteWord input (natLt input B Q) S Z).output
  intro x
  by_cases h : b x < q x <;> simp only [h,putH,dite_true,dite_false,ite_true,ite_false] <;> rfl

theorem headerCommands (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b))
    (H : Computes r u header) :
    Commands r u (fun x => (write (q x) (b x) (header x)).map rawStep) := by
  let n := fun x => (header x).length
  let p := fun i : Range n => i.1
  have L := len input H
  have a := room input L
  have I := V19CircuitProofTable.index input L
  have D := (V19RoutineProofPair.tail a).seq (H.restrict p)
  have bit := readBit (v := fun i => (header (p i)).get) (i := fun i => i.2) a
    (D.output (fun _ => (List.ofFn_get _).symm)) I
  have R := pulseX a (lift input L Q) (plus a (lift input L B) I)
  have Z : Commands (source n r) (extended n u) (fun _ => []) := literal a [false]
  simp only [write,List.map_flatMap]
  apply flat input L (f := fun x i =>
    (if (header x).get i then putX (q x) (b x + i.val) else []).map rawStep)
  apply (byBit a bit R Z).output
  intro i
  dsimp only [p]
  split <;> rfl

theorem uniform (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b))
    (C : Computes r u (digits c)) :
    Commands r u (fun x => (draw (q x) (b x) (c x)).map rawStep) := by
  simp only [draw,List.map_flatMap]
  exact flat input C (f := fun x i => (putH (q x) (b x + i.val)).map rawStep)
    (pulseH (room input C) (lift input C Q)
      (plus (room input C) (lift input C B) (V19CircuitProofTable.index input C)))

/-- No arithmetic advice is needed for the typed gate addresses. -/
theorem commands (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b))
    (H : Computes r u header) (C : Computes r u (digits c)) :
    Commands r u (fun x => (init (q x) (b x) (header x) (c x)).map rawStep) := by
  simp only [init,List.map_append]
  exact concatenate input (headerCommands input Q B H) (uniform input Q (plus input B (len input H)) C)

end OwfCommit.V19DrawProofInitCommands
