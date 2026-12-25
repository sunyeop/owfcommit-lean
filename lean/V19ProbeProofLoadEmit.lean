import V19ProbeProofLoadBits

/-! Uniform emission for addressed input loading. The address table uses
unary codes 0 and 1 for constants and j+2 for data wire j. -/
namespace OwfCommit.V19ProbeProofLoad
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofLoop V19RoutineProofSub
open V19RoutineProofTable (Given)
open V19RoutineProofRelease (literal)
open V19CircuitProofTable (room index lift extended)
open V19RoutineProofPredicate (iteWord natEq natLt branch)
open V19RoutineProofSequence (serial)
open V19DecodeProofList (Commands)
open V19SelectProofCommands (one flat)
open V19GateStream (rawStep encodeStep)
open V19FiniteGateSet (RawStep)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable {d n : ℕ}

theorem copy_rule (i : Fin n) (a : Address d) :
    (copy i a).map rawStep =
      if code a = 0 then [] else
      if code a = 1 then [⟨.x (d+i.val),false⟩] else
      [⟨.cnot (code a-2) (d+i.val),false⟩] := by
  rcases a with (_ | j)
  · rename_i b
    cases b <;> rfl
  · simp only [code,ite_eq_right (show j.val+2 ≠ 0 by omega),
      ite_eq_right (show j.val+2 ≠ 1 by omega),Nat.add_sub_cancel]
    rfl

end

variable {X : Type} {r d n : X → ℕ} {u : X → Word}

theorem copy_emit {i : ∀ x, Fin (n x)} {a : ∀ x, Address (d x)}
    (input : Fits r u) (D : Computes r u (digits d))
    (I : Computes r u (digits fun x => (i x).val))
    (A : Computes r u (digits fun x => code (a x))) :
    Commands r u (fun x => (copy (i x) (a x)).map rawStep) := by
  have target := plus input D I
  have B := literal input [false]
  have T := one input (V19SelectProofCommands.x input B target)
  have C := one input (V19SelectProofCommands.cnot input B (minus input A (number input 2)) target)
  apply (iteWord input (natEq input A (number input 0)) B
    (iteWord input (natEq input A (number input 1)) T C)).output
  intro x
  simp only [copy_rule,apply_ite (serial encodeStep)]
  split <;> rfl

theorem load_emit {address : ∀ x, Fin (n x) → Address (d x)}
    (input : Fits r u) (D : Computes r u (digits d)) (N : Computes r u (digits n))
    (A : Given r u n (fun x i => ones (code (address x i)))) :
    Commands r u (fun x => (load (address x)).map rawStep) := by
  have h := room input N
  have body := copy_emit (a := fun i : Range n => address i.1 i.2) (i := fun i => i.2)
    h (lift input N D) (index input N) A
  apply (flat (f := fun x i => (copy i (address x i)).map rawStep) input N body).output
  intro x
  simp only [load,List.map_flatMap]

end
end OwfCommit.V19ProbeProofLoad
