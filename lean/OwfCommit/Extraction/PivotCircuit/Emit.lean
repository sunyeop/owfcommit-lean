import OwfCommit.Extraction.PivotCircuit.Raw
import OwfCommit.Extraction.PivotCircuit.Native
import OwfCommit.Circuits.Wiring.Layout
import OwfCommit.Simulation.Randomness.InitCommands
import OwfCommit.Circuits.RowOperators.Code

/-! Uniform generation of every gate from five public fields. The physical
instruction stream depends on the controller machine and the dimensions,
not on arbitrary tables of quantum operators. -/
namespace OwfCommit.PivotCircuitEmit

open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSub WordAlgorithmGrowth
open WordAlgorithmTable (Given)
open WordAlgorithmSum (testLt)
open WordAlgorithmPredicate (natLt iteWord branch)
open GateArithmeticTable (room index lift)
open WordAlgorithmList (concatenate)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (readBit byBit)
open HonestImplementationBits (len)
open VerifierInputList (Commands)
open GateStreamCodeCommands (one flat)
open UniformWordMachine (Machine)
open PivotCircuitWire (wires wire width total)
open PivotCircuitRaw (writes front)
open PivotCircuitPlan (config)
open CoherentSimulationShape (workspace)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open GateArithmeticPacket (cat)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

theorem address (p n s w : ℕ) (i : Fin (p+n+2)) :
    (wires p n s w i).val = if i.val < 2 then p + (n+1) + i.val else i.val - 2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [wires,wire,PivotCircuitWire.aux]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [wires,wire,PivotCircuitWire.aux,Nat.add_assoc,
      Nat.mod_eq_of_lt (show 1 < p + (n+2) by omega)]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · simp [wires,wire,PivotCircuitWire.mem]
  · simp [wires,wire,PivotCircuitWire.out]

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
  have gate := one input (GateStreamCodeCommands.x input (f := fun _ => false) (literal input [false]) pos)
  have save := one input (GateStreamCodeCommands.cnot input (f := fun _ => false)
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
  have N := CircuitWiringLayout.workspace_digits B₀ M input P K (number input 2) W H
  exact plus input (plus input N (number input 1)) (plus input (number input 2) (plus input K K))

theorem tag : Computes r u (digits fun x =>
    (PivotCircuitNative.tag (work x) (k x+k x)).val) := by
  have N := CircuitWiringLayout.workspace_digits B₀ M input P K (number input 2) W H
  exact plus input N (number input 0)

theorem start : Commands r u (fun x =>
    (PivotCircuitInit.init (k x+k x) (B₀ x) M).map rawStep) := by
  have N := CircuitWiringLayout.workspace_digits B₀ M input P K (number input 2) W H
  have totalSize := plus input P (slots M input P K W H)
  have hdr : Computes r u (fun x => front (B₀ x)) :=
    cat input (literal input [false]) (cat input H (literal input [false,false,false]))
  have Z := plus input N (number input 1)
  have R := flat input Z (f := fun x j =>
    writes (p x + width (work x) (k x+k x)) (p x) (work x) (w x) (front (B₀ x)) j.val)
    (writes_commands (room input Z) (lift input Z totalSize) (lift input Z P) (lift input Z N)
      (lift input Z W) ((WordAlgorithmPair.tail (room input Z)).seq
        (hdr.restrict fun i : WordAlgorithmLoop.Range (fun x => work x + 1) => i.1))
      (index input Z))
  exact R.output fun x => congrArg (serial encodeStep)
    (PivotCircuitRaw.stream (k x + k x) (B₀ x) M).symm

theorem body : Commands r u (fun x =>
    (PivotCircuitRun.body (p x) (k x) (w x) (header x) M).map rawStep) := by
  have S : CircuitWiringLayoutSizes.Sizes r u B₀ :=
    ⟨input,P,K,number input 2,W,len input H⟩
  have A := CircuitWiringLayoutEmit.stage_commands S M (fun _ => ⟨0,Nat.zero_lt_succ _⟩)
    (number input 0)
  have B := CircuitWiringLayoutEmit.stage_commands S M (fun _ => ⟨1,Nat.lt_succ_self 1⟩)
    (number input 1)
  simp only [PivotCircuitRun.body,List.map_append]
  exact concatenate input (concatenate input A B) (CircuitWiringLayoutEmit.conclude_commands S M)

theorem commands : Commands r u (fun x =>
    (PivotCircuitNative.program (k x) (p x) (w x) (header x) M).map rawStep) := by
  have N := CircuitWiringLayout.workspace_digits B₀ M input P K (number input 2) W H
  have localSize := CircuitWiringLayout.physical_digits B₀ M input P K (number input 2) W H
  have target := plus input (plus input P (slots M input P K W H)) W
  have E := CircuitWiringCommands.commands
    (fun x => wires (p x) (work x) (k x+k x) (w x))
    (fun x => PivotCircuitRun.body (p x) (k x) (w x) (header x) M)
    input localSize target (mapped input P N) (body M input P K W H)
  simp only [PivotCircuitNative.program,List.map_append]
  exact concatenate input (start M input P K W H) E

end
end OwfCommit.PivotCircuitEmit
