import V19EndProofPosition
import V19EndProofAssemble
import V19EndProofObserved

/-! The canonical six-call script for a family of successfully parsed rows. -/
namespace OwfCommit.V19EndProofCompile
open V19UniformSender (Program width memory)
open V19EndProofModel (Position Parsed protocol sender model actual)
open V19EndProofActual (measured readWord prepareWord)
open V19EndProofScript (Script Built)
open V19PublicKey V19IndexedWireHash
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofHistory
open V19FairTapeMachine (WidthCode)
open V19ResponderProofLink (Final)
open V19FlowProofPlan (Bounded)
open V19EndTableProof (cost)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    (p : ∀ x, Position I f H (n x)) (D : ∀ x, Parsed I f H (n x) (i x) (p x))
    (positive : ∀ x, 1 ≤ n x) (a : ∀ x, Bits (F.width (n x))) (pol : X → Bool)

include hf C W in
theorem build (input : Fits r u) (R : Computes r u (digits r))
    (N : Computes r u (digits n)) (J : Computes r u (digits fun x => (i x).val))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (T : History r u (fun x => (p x).transcript))
    (U : Computes r u (fun x => (p x).control))
    (O : Computes r u (fun x => [pol x]))
    (tr : ∀ x, (D x).transcript = (p x).transcript) :
    ∃ S : ∀ x, Script (width H (n x)) (F.width (n x)),
      Built r u S ∧ ∀ x, (S x).prepare = prepareWord H (n x) (p x).transcript (p x).control ∧
        V19EndProofRow.Checks (model H (p x) (D x) (positive x) (a x) (pol x)) (S x) := by
  have payload := V19HonestProofBits.width input V
  have dim := (V19SendProofUniform.sizes H input N).1
  have T' : History r u (fun x => (D x).transcript) :=
    T.output fun x => congrArg V19RoutineProofTrace.record (tr x).symm
  have target := V19ClosingProof.chosen hf C W D input N J T' positive V
  obtain ⟨accept,pick,sign,answer⟩ :=
    V19ClosingProof.uniform hf C W H p D positive input N J T U
  have prep := V19EndProofObserved.prepare H input N T U
  have read := V19EndProofObserved.gates H input N T U

  obtain ⟨g,G,L⟩ := V19EndProofTurn.build
    (fun x => readWord H (n x) (p x).transcript (p x).control)
    input R dim read
    (fun x => (measured (protocol I f) H (n x) (p x).transcript (p x).control).flag)
    pol (fun x => V19EndProofEffects.chosen (D x) (positive x) (a x))
    (V19EndProofObserved.sign (protocol I f) H N T U O) target
  exact V19EndProofAssemble.build
    (fun x => model H (p x) (D x) (positive x) (a x) (pol x))
    (fun x => prepareWord H (n x) (p x).transcript (p x).control) g
    input R dim payload prep G
    (fun x => V19EndProofModel.turns H (p x) (D x) (positive x) (a x) (pol x) (g x) (L x))
    target accept pick sign answer

end
end OwfCommit.V19EndProofCompile
