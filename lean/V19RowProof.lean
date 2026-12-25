import V19RowProofAction
import V19RowProofCode
import V19SelectProofControl

/-! Uniform physical query of a CHV full-space node. The two temporary
wires start and finish at zero. The row and the encoded sender record
can be in an arbitrary joint superposition. -/
namespace OwfCommit.V19RowProof

open Matrix ClassicalInteraction SimulatorCost V19HeavyParentInstrument
open V19FiniteGateSet (basis)
open V19RowProofSpec (Setup frame data port)
open V19RowProofMark (mark)
open V19RowProofExchange (record exchange)
open V19RowProofPrepare (prepare)
open V19OpeningNativeControl (dataWire)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofRelease (literal)
open V19RoutineProofList (concatenate)
open V19GateStream (rawStep)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Query

variable {p k w d : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
    (S : Setup P p k)

abbrev word : Steps (p+k+w+2) := V19RowProofAction.circuit S

theorem action (h : Bits w) :
    run (word S) * insert (port S h) = insert (port S h) * V19CHVFullSpaceNode.gate P h :=
  V19RowProofAction.action S h

theorem adjoint (h : Bits w) :
    run (backward (word S)) * insert (port S h) =
      insert (port S h) * (V19CHVFullSpaceNode.gate P h)ᴴ := by
  have u : (run (word S))ᴴ * run (word S) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary (word S)))
  rw [run_backward]
  calc
    _ = (run (word S))ᴴ * ((insert (port S h) * V19CHVFullSpaceNode.gate P h) *
        (V19CHVFullSpaceNode.gate P h)ᴴ) := by
      rw [Matrix.mul_assoc (insert (port S h)),V19CHVFullSpaceNode.gate_cogram,Matrix.mul_one]
    _ = _ := by rw [← action,← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul]

def replyWire : Fin (p+k+w+2) := dataWire (record p w S.reply)

theorem reply_val : (replyWire S).val = p + S.reply.val := rfl

theorem reply (h : Bits w) (i : Fin (V19CHVFullSpaceNode.dim P)) :
    (basis _).symm (port S h i) (replyWire S) =
      V19CHVFullSpaceNode.binary P ((V19CHVFullSpaceNode.layout P).symm i).2 := by
  rw [V19RowProofSpec.port_apply,Equiv.symm_apply_apply]
  simp [replyWire,dataWire,record,frame,S.bit]

end Query

section Uniform

variable {X : Type} {r p k w d : X → ℕ} {u : X → Word}
    {Q : X → Type} {P : ∀ x, Bits (w x) → Program (Option (Bool × Q x)) (d x)}
    (S : ∀ x, Setup (P x) (p x) (k x))

theorem commands (input : Fits r u) (H : Computes r u (digits p))
    (K : Computes r u (digits k)) (W : Computes r u (digits w))
    (T : Computes r u (digits fun x => (S x).tag.val))
    (C : Commands r u (fun x => (S x).init.map rawStep)) :
    Commands r u (fun x => (word (S x)).map rawStep) := by
  have N := plus input (plus input H K) W
  have A : Commands r u (fun x => (mark (S x)).map rawStep) :=
    V19SelectProofCommands.one input (V19SelectProofCommands.cnot input
      (f := fun _ => false) (literal input [false]) (plus input H T) N)
  have B : Commands r u (fun x => (prepare (S x)).map rawStep) :=
    V19SelectProofControl.emit (ops := fun x => (S x).init) input N C
  have E := V19RowProofCode.swap input H K W (fun x => Nat.zero_lt_of_lt (S x).tag.isLt)
  have BA := V19RowProofCode.inverse input (l := fun x => mark (S x)) A
  have BB := V19RowProofCode.inverse input (l := fun x => prepare (S x)) B
  simp only [word,V19RowProofAction.circuit,V19CHVQueryReflection.word,List.map_append]
  exact concatenate input (concatenate input A
    (concatenate input (concatenate input BB E) B)) BA

end Uniform
end
end OwfCommit.V19RowProof
