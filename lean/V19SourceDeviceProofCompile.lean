import V19SourceDeviceProofModel
import V19SourceDeviceProofAssemble
import V19SourceDeviceProofUniform
import V19EndProofObserved

/-! The canonical six-call script for a family of successfully parsed rows. -/
namespace OwfCommit.V19SourceDeviceProof
open V19UniformSender (Program width memory)
open V19EndProofModel (Position protocol sender)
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
    (p : ∀ x, Position I f H (n x)) (D : ∀ x, Second I f H (n x) (i x) (p x))
    (pol : X → Bool)

include hf C W in
theorem build_pair (input : Fits r u) (R : Computes r u (digits r))
    (N : Computes r u (digits n)) (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (U : Computes r u (fun x => (p x).control))
    (O : Computes r u (fun x => [pol x]))
    :
    ∃ S : ∀ x, Script (width H (n x)) (width H (n x)+1),
      Built r u S ∧ ∀ x, (S x).prepare = prepareWord H (n x) (p x).transcript (p x).control ∧
        PairChecks (pairModel H (p x) (D x) (pol x)) (S x) := by
  have dim := (V19SendProofUniform.sizes H input N).1
  obtain ⟨accept,pick,sign⟩ :=
    uniform hf C W (protocol I f) H p D input N J T U
  have prep := V19EndProofObserved.prepare H input N T U
  have read := V19EndProofObserved.gates H input N T U

  obtain ⟨g,G,L⟩ := V19EndProofTurn.build
    (fun x => readWord H (n x) (p x).transcript (p x).control)
    input R dim read
    (fun x => (measured (protocol I f) H (n x) (p x).transcript (p x).control).flag)
    pol (fun _ => true)
    (V19EndProofObserved.sign (protocol I f) H N T U O) (V19RoutineProofRelease.literal input [true])
  exact pair_build
    (fun x => pairModel H (p x) (D x) (pol x))
    (fun x => prepareWord H (n x) (p x).transcript (p x).control) (fun x _ => g x true)
    input R dim prep (fun _ => G true)
    (fun x => pair_turns H (p x) (D x) (pol x) (g x) (L x))
    accept pick sign

end
end OwfCommit.V19SourceDeviceProof
