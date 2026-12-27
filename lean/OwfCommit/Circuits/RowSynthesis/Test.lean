import OwfCommit.Circuits.RowSynthesis.Lookup

/-! The measured row is accepted exactly when all required passive
wires match their reset pattern and the ticket is a live unflipped one. -/
namespace OwfCommit.RowSynthesisTest

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmBit (byBit uniformBits)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (Checks)
open WordAlgorithmEqual (bits)
open GateArithmeticPacket (cat)
open RowSynthesisLayout
open RowSynthesisPost (found)
open RowSynthesisReform (list_append)
open RowSynthesisFrames (active pack response record)
open RowSynthesisLabels (bit_serial)
open RowSynthesisPlaces (ready)
open RowSynthesisRepeat (zero)
open RowSynthesisLookup (mark label_eq fetch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

def saved (z : Design) (v : Bits z.t) : z.Y := found z.w z.c z.n z.k v

def pattern (z : Design) (v : Bits z.t) (use : Bool) :=
  ready z.c z.n z.k (if use then saved z v else zero _) (zero z.n) false (mark z v)

theorem zeroes (n : ℕ) : List.ofFn (zero n) = List.replicate n false :=
  List.ofFn_const n false

theorem list (z : Design) (v : Bits z.t) (use : Bool) :
    List.ofFn (pattern z v use) =
      ((List.ofFn (v ∘ active z.w z.b z.n z.k) ++ [false]) ++ List.replicate z.n false) ++
      ((((if use then List.ofFn (saved z v) else List.replicate (z.w+1) false) ++
        List.replicate z.w false) ++ List.replicate z.n false) ++ List.replicate (z.k+1) false) := by
  cases use <;> simp only [pattern,ready,pack,response,record,list_append,label_eq,bit_serial,
    zeroes,ite_true,Bool.false_eq_true,ite_false]

variable {X : Type} {r : X → ℕ} {u : X → Word} {z : X → Design}
  (S : Sizes r u z) {v : ∀ x, Bits (z x).t} {use : X → Bool}
  (V : Computes r u (fun x => List.ofFn (v x))) (U : Computes r u (fun x => [use x]))

include S V in
theorem target : Computes r u (fun x => List.ofFn (saved (z x) (v x))) :=
  fetch S.input S.targetPos V

include S V U in
theorem template : Computes r u (fun x => List.ofFn (pattern (z x) (v x) (use x))) := by
  have h := S.input
  have N := uniformBits h S.probes false
  have Z := uniformBits h S.row false
  have T := byBit h U (target S V) (uniformBits h S.y false)
  have A := cat h (cat h (fetch h S.activePos V) (literal h [false])) N
  have B := cat h (cat h (cat h T Z) N) (uniformBits h S.gridSpace false)
  exact (cat h A B).output fun _ => (list ..).symm

include S V U in
theorem test : Checks r u (fun x => v x = pattern (z x) (v x) (use x) ∧
    (mark (z x) (v x)).2.1 = some false) :=
  WordAlgorithmPredicate.and S.input (bits S.input V (template S V U))
    (RowSynthesisLookup.ticket S V)

end
end OwfCommit.RowSynthesisTest
