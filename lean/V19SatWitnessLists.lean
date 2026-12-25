import V19SatWitnessPick

/-! Serialize a vertex list in either direction. The direction changes the order
of whole vertices while the unary codes keep their trailing zero. -/
namespace OwfCommit.V19Sat.WitnessUniform

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin (digits plus)
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofLoop (Range)
open V19RoutineProofTable (table)
open V19CircuitProofTable (room source extended index)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks transfer natLt iteWord)
open V19ResponderProofData (Access)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r v c n : X → ℕ} {u : X → Word}

def render {v c : ℕ} (back : Bool) (l : List (Vertex v c)) : Word :=
  (if back then l.reverse else l).flatMap (fun z => unary (number z))

def Both (r : X → ℕ) (u : X → Word) (l : ∀ x, List (Vertex (v x) (c x))) : Prop :=
  ∀ back : Bool, Computes r u (fun x => render back (l x))

variable {l k : ∀ x, List (Vertex (v x) (c x))}

theorem singleton (H : Fits r u) (z : ∀ x, Vertex (v x) (c x))
    (Z : Num r u (fun x => number (z x))) :
    Both r u (fun x => [z x]) := by
  intro back
  apply (cat H Z (literal H [false])).output
  intro x
  cases back <;> simp [render,unary,digits,V19StackProofUnary.ones]

theorem combine (H : Fits r u) (L : Both r u l) (K : Both r u k) :
    Both r u (fun x => l x ++ k x) := by
  intro back
  cases back
  · apply (cat H (L false) (K false)).output
    intro x
    simp [render]
  · apply (cat H (K true) (L true)).output
    intro x
    simp [render]

theorem optional {P : X → Prop} [DecidablePred P] (H : Fits r u) (A : Checks r u P)
    (L : Both r u l) : Both r u (fun x => if P x then l x else []) := by
  intro back
  apply (iteWord H A (L back) (literal H [])).output
  intro x
  by_cases hp : P x <;> simp [hp,render]

theorem many (H : Fits r u) (N : Num r u n)
    (f : ∀ x, Fin (n x) → List (Vertex (v x) (c x)))
    (E : Both (source n r) (extended n u) (fun z => f z.1 z.2)) :
    Both r u (fun x => (List.finRange (n x)).flatMap (f x)) := by
  intro back
  cases back with
  | false =>
    apply (table H N (f := fun x i => render false (f x i)) (E false)).output
    intro x
    simp [render,List.flatMap_assoc]
  | true =>
    have R := (V19CircuitProofTable.backward H N).seq
      ((E true).restrict V19CircuitProofTable.rev)
    apply (table H N (f := fun x i => render true (f x i.rev)) R).output
    intro x
    simp [render,List.reverse_flatMap,List.finRange_reverse,List.flatMap_map,List.flatMap_assoc]

end
end OwfCommit.V19Sat.WitnessUniform
