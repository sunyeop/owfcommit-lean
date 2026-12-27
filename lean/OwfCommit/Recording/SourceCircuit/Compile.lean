import OwfCommit.Recording.SourceCircuit.Model
import OwfCommit.Recording.SourceCircuit.Assemble
import OwfCommit.Recording.SourceCircuit.Uniform
import OwfCommit.Extraction.SenderMemory.Observed

/-! The canonical six-call script for a family of successfully parsed rows. -/
namespace OwfCommit.SourceCircuit
open SenderMachine (Program width memory)
open SenderMemoryModel (Position protocol sender)
open SenderMemoryActual (measured readWord prepareWord)
open SenderMemoryScript (Script Built)
open PublicHashKey IndexedWireHash
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmHistory
open FairTapeMachine (WidthCode)
open ResponseSamplerLink (Final)
open MeasuredProgramPlan (Bounded)
open TerminalTable (cost)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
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
  have dim := (SenderCircuitUniform.sizes H input N).1
  obtain ⟨accept,pick,sign⟩ :=
    uniform hf C W (protocol I f) H p D input N J T U
  have prep := SenderMemoryObserved.prepare H input N T U
  have read := SenderMemoryObserved.gates H input N T U

  obtain ⟨g,G,L⟩ := SenderMemoryTurn.build
    (fun x => readWord H (n x) (p x).transcript (p x).control)
    input R dim read
    (fun x => (measured (protocol I f) H (n x) (p x).transcript (p x).control).flag)
    pol (fun _ => true)
    (SenderMemoryObserved.sign (protocol I f) H N T U O) (WordAlgorithmRelease.literal input [true])
  exact pair_build
    (fun x => pairModel H (p x) (D x) (pol x))
    (fun x => prepareWord H (n x) (p x).transcript (p x).control) (fun x _ => g x true)
    input R dim prep (fun _ => G true)
    (fun x => pair_turns H (p x) (D x) (pol x) (g x) (L x))
    accept pick sign

end
end OwfCommit.SourceCircuit
