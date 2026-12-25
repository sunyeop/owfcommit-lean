import V19HonestProofClassical
import V19RoutineProofEqual

/-! Compute the source image on arbitrary serialized messages with both length and zero-padding checks. -/
namespace OwfCommit.V19HonestProofImage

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
open V19UniformInverter (ClassicalCode inputWord)
open V19Parameters (pad inputWidth image)
open V19RoutineProofPredicate V19HonestProofClassical
open V19HashProofValid (sized of_sized)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} (C : ClassicalCode d) {X : Type} {r n : X → ℕ} {u w : X → Word}

theorem complete (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u w)
    (D : Computes r u (digits fun x => d (n x))) (ok : ∀ x, ((w x).take (n x)).length = n x) :
    Computes r u (fun x => image (C.eval (n x)) (w x)) := by
  let v := fun x => sized ((w x).take (n x)) (ok x)
  have part (x : X) : List.ofFn (v x) = (w x).take (n x) := of_sized ..
  have read : Computes r u (fun x => List.ofFn (v x)) :=
    (take input V N).output fun x => (part x).symm
  have K := maximum input N D
  have padded := padding input read K
  have value := padding input (evaluate C input read D) K
  apply (iteWord input (V19RoutineProofEqual.words input padded V) value (literal input [])).output
  intro x
  rw [image,← part x,decodeBits_ofFn]
  rfl

theorem computed (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u w)
    (D : Computes r u (digits fun x => d (n x))) :
    Computes r u (fun x => image (C.eval (n x)) (w x)) := by
  let good (x : X) := ((w x).take (n x)).length = n x
  apply branch input (natEq input (len input (take input V N)) N)
  · let p := Subtype.val (p := good)
    exact complete C (Poly.restrict input p) (N.restrict p) (V.restrict p) (D.restrict p)
      (fun i => i.property)
  · let p := Subtype.val (p := fun x => ¬ good x)
    apply (literal (Poly.restrict input p) []).output
    intro i
    have bad : ((w i.val).take (n i.val)).length ≠ n i.val := i.property
    simp only [image,decodeBits,dite_eq_right bad]

theorem from_owf {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u w) :
    Computes r u (fun x => image (f (n x)) (w x)) := by
  obtain ⟨C,agree⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at agree
  rw [← agree]
  exact computed C input N V (V19RoutineProofWidth.invoke W input N)

end OwfCommit.V19HonestProofImage
