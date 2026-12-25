import V19PivotProofRaw
import V19PivotProofNative
import V19WireProofLayout
import V19DrawProofInitCommands
import V19RowProofCode

/-! Uniform generation of every gate from five public fields. The physical
instruction stream depends on the controller machine and the dimensions,
not on arbitrary tables of quantum operators. -/
namespace OwfCommit.V19PivotProofEmit

open V19StackProofCode V19StackProofUnary
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofSub V19RoutineProofGrowth
open V19RoutineProofTable (Given)
open V19RoutineProofSum (testLt)
open V19RoutineProofPredicate (natLt iteWord branch)
open V19CircuitProofTable (room index lift)
open V19RoutineProofList (concatenate)
open V19RoutineProofRelease (literal)
open V19RoutineProofBit (readBit byBit)
open V19HonestProofBits (len)
open V19DecodeProofList (Commands)
open V19SelectProofCommands (one flat)
open V19UniformWordMachine (Machine)
open V19PivotProofWire (wires wire width total)
open V19PivotProofRaw (writes front)
open V19PivotProofPlan (config)
open V19CoherentProofShape (workspace)
open V19GateStream (rawStep encodeStep)
open V19RoutineProofSequence (serial)
open V19CircuitProofPacket (cat)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

theorem address (p n s w : ℕ) (i : Fin (p+n+2)) :
    (wires p n s w i).val = if i.val < 2 then p + (n+1) + i.val else i.val - 2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [wires,wire,V19PivotProofWire.aux]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [wires,wire,V19PivotProofWire.aux,Nat.add_assoc,
      Nat.mod_eq_of_lt (show 1 < p + (n+2) by omega)]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · simp [wires,wire,V19PivotProofWire.mem]
  · simp [wires,wire,V19PivotProofWire.out]

variable {X : Type} {r p n s w c j src dst : X → ℕ} {u header : X → Word}

theorem mapped (input : Fits r u) (P : Computes r u (digits p))
    (N : Computes r u (digits n)) :
    Given r u (fun x => p x + n x + 2)
      (fun x i => ones ((wires (p x) (n x) (s x) (w x)) i).val) := by
  have Q := plus input (plus input P N) (number input 2)
  have a := room input Q
  have i := index input Q
  have L := number a 2
  have G := plus input P (plus input N (number input 1))
  simp only [address]
  exact testLt a i L (plus a (lift input Q G) i) (minus a i L)

theorem writes_commands (input : Fits r u) (S : Computes r u (digits src))
    (D : Computes r u (digits dst)) (N : Computes r u (digits n)) (C : Computes r u (digits c))
    (H : Computes r u header) (J : Computes r u (digits j)) :
    Commands r u (fun x => writes (src x) (dst x) (n x) (c x) (header x) (j x)) := by
  have pos := plus input D J
  have hlen := len input H
  have Z : Commands r u (fun _ => []) := literal input [false]
  have gate := one input (V19SelectProofCommands.x input (f := fun _ => false) (literal input [false]) pos)
  have save := one input (V19SelectProofCommands.cnot input (f := fun _ => false)
    (literal input [false]) (plus input S (minus input J hlen)) pos)
  have rest := iteWord input (natLt input J (plus input hlen C)) save
    (iteWord input (natLt input J N) Z gate)
  apply branch input (natLt input J hlen)
  · let A := {x : X // j x < (header x).length}
    let a := fun x : A => x.val
    have fit := Poly.restrict input a
    have bit := readBit (v := fun x => (header (a x)).get)
      (i := fun x => ⟨j (a x),x.property⟩) fit
      ((H.restrict a).output fun _ => (List.ofFn_get _).symm) (J.restrict a)
    apply (byBit fit bit (gate.restrict a) (Z.restrict a)).output
    intro x
    dsimp only
    rw [writes,dite_eq_left x.property]
    simp only [a,List.get_eq_getElem]
    split <;> rfl
  · let a := fun x : {x : X // ¬ j x < (header x).length} => x.val
    apply (rest.restrict a).output
    intro x
    dsimp only
    rw [writes,dite_eq_right x.property]
    simp only [a]
    split <;> try rfl
    split <;> rfl

variable {k : X → ℕ} (M : Machine) (input : Fits r u) (P : Computes r u (digits p))
  (K : Computes r u (digits k)) (W : Computes r u (digits w)) (H : Computes r u header)

local notation "B₀" => (fun x : X => config (p x) (k x) (w x) (header x))
local notation "work" => (fun x : X => workspace (B₀ x) M)

include input P K W H

theorem slots : Computes r u (digits fun x => width (work x) (k x + k x)) := by
  have N := V19WireProofLayout.workspace_digits B₀ M input P K (number input 2) W H
  exact plus input (plus input N (number input 1)) (plus input (number input 2) (plus input K K))

theorem tag : Computes r u (digits fun x =>
    (V19PivotProofNative.tag (work x) (k x+k x)).val) := by
  have N := V19WireProofLayout.workspace_digits B₀ M input P K (number input 2) W H
  exact plus input N (number input 0)

theorem start : Commands r u (fun x =>
    (V19PivotProofInit.init (k x+k x) (B₀ x) M).map rawStep) := by
  have N := V19WireProofLayout.workspace_digits B₀ M input P K (number input 2) W H
  have totalSize := plus input P (slots M input P K W H)
  have hdr : Computes r u (fun x => front (B₀ x)) :=
    cat input (literal input [false]) (cat input H (literal input [false,false,false]))
  have Z := plus input N (number input 1)
  have R := flat input Z (f := fun x j =>
    writes (p x + width (work x) (k x+k x)) (p x) (work x) (w x) (front (B₀ x)) j.val)
    (writes_commands (room input Z) (lift input Z totalSize) (lift input Z P) (lift input Z N)
      (lift input Z W) ((V19RoutineProofPair.tail (room input Z)).seq
        (hdr.restrict fun i : V19RoutineProofLoop.Range (fun x => work x + 1) => i.1))
      (index input Z))
  exact R.output fun x => congrArg (serial encodeStep)
    (V19PivotProofRaw.stream (k x + k x) (B₀ x) M).symm

theorem body : Commands r u (fun x =>
    (V19PivotProofRun.body (p x) (k x) (w x) (header x) M).map rawStep) := by
  have S : V19WireProofLayoutSizes.Sizes r u B₀ :=
    ⟨input,P,K,number input 2,W,len input H⟩
  have A := V19WireProofLayoutEmit.stage_commands S M (fun _ => ⟨0,Nat.zero_lt_succ _⟩)
    (number input 0)
  have B := V19WireProofLayoutEmit.stage_commands S M (fun _ => ⟨1,Nat.lt_succ_self 1⟩)
    (number input 1)
  simp only [V19PivotProofRun.body,List.map_append]
  exact concatenate input (concatenate input A B) (V19WireProofLayoutEmit.conclude_commands S M)

theorem commands : Commands r u (fun x =>
    (V19PivotProofNative.program (k x) (p x) (w x) (header x) M).map rawStep) := by
  have N := V19WireProofLayout.workspace_digits B₀ M input P K (number input 2) W H
  have localSize := V19WireProofLayout.physical_digits B₀ M input P K (number input 2) W H
  have target := plus input (plus input P (slots M input P K W H)) W
  have E := V19WireProofCommands.commands
    (fun x => wires (p x) (work x) (k x+k x) (w x))
    (fun x => V19PivotProofRun.body (p x) (k x) (w x) (header x) M)
    input localSize target (mapped input P N) (body M input P K W H)
  simp only [V19PivotProofNative.program,List.map_append]
  exact concatenate input (start M input P K W H) E

end
end OwfCommit.V19PivotProofEmit
