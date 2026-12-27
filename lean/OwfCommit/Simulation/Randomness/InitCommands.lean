import OwfCommit.Simulation.Randomness.Init
import OwfCommit.Machines.GateStreams.Commands

/-! Generate the physical initialization word by uniform finite programs.
Both wire offsets and header bits may depend on the public input. -/
namespace OwfCommit.SimulatorCoinsInitCommands

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open HonestImplementationBits (len)
open WordAlgorithmPredicate (natLt iteWord)
open WordAlgorithmList (concatenate)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputList (Commands)
open GateStreamCodeCommands (one flat)
open SimulatorCoinsInitWord (write draw putX putH)
open SimulatorCoinsInit (init)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Type} {r q b c : X → ℕ} {u header : X → Word}

theorem pulseX (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b)) :
    Commands r u (fun x => (putX (q x) (b x)).map rawStep) := by
  have S := one input (GateStreamCodeCommands.x input (f := fun _ => false) (literal input [false]) B)
  have Z : Commands r u (fun _ => []) := literal input [false]
  apply (iteWord input (natLt input B Q) S Z).output
  intro x
  by_cases h : b x < q x <;> simp only [h,putX,dite_true,dite_false,ite_true,ite_false] <;> rfl

theorem pulseH (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b)) :
    Commands r u (fun x => (putH (q x) (b x)).map rawStep) := by
  have S := one input (GateStreamCodeCommands.h input (f := fun _ => false) (literal input [false]) B)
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
  have I := GateArithmeticTable.index input L
  have D := (WordAlgorithmPair.tail a).seq (H.restrict p)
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
      (plus (room input C) (lift input C B) (GateArithmeticTable.index input C)))

/-- No arithmetic advice is needed for the typed gate addresses. -/
theorem commands (input : Fits r u) (Q : Computes r u (digits q)) (B : Computes r u (digits b))
    (H : Computes r u header) (C : Computes r u (digits c)) :
    Commands r u (fun x => (init (q x) (b x) (header x) (c x)).map rawStep) := by
  simp only [init,List.map_append]
  exact concatenate input (headerCommands input Q B H) (uniform input Q (plus input B (len input H)) C)

end OwfCommit.SimulatorCoinsInitCommands
