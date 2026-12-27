import OwfCommit.Extraction.SenderMemory.Position
import OwfCommit.Extraction.SenderMemory.Assemble
import OwfCommit.Extraction.SenderMemory.Observed

/-! The canonical six-call script for a family of successfully parsed rows. -/
namespace OwfCommit.SenderMemoryCompile
open SenderMachine (Program width memory)
open SenderMemoryModel (Position Parsed protocol sender model actual)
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
        SenderMemoryRow.Checks (model H (p x) (D x) (positive x) (a x) (pol x)) (S x) := by
  have payload := HonestImplementationBits.width input V
  have dim := (SenderCircuitUniform.sizes H input N).1
  have T' : History r u (fun x => (D x).transcript) :=
    T.output fun x => congrArg WordAlgorithmTrace.record (tr x).symm
  have target := QueryReadout.chosen hf C W D input N J T' positive V
  obtain ⟨accept,pick,sign,answer⟩ :=
    QueryReadout.uniform hf C W H p D positive input N J T U
  have prep := SenderMemoryObserved.prepare H input N T U
  have read := SenderMemoryObserved.gates H input N T U

  obtain ⟨g,G,L⟩ := SenderMemoryTurn.build
    (fun x => readWord H (n x) (p x).transcript (p x).control)
    input R dim read
    (fun x => (measured (protocol I f) H (n x) (p x).transcript (p x).control).flag)
    pol (fun x => SenderMemoryEffects.chosen (D x) (positive x) (a x))
    (SenderMemoryObserved.sign (protocol I f) H N T U O) target
  exact SenderMemoryAssemble.build
    (fun x => model H (p x) (D x) (positive x) (a x) (pol x))
    (fun x => prepareWord H (n x) (p x).transcript (p x).control) g
    input R dim payload prep G
    (fun x => SenderMemoryModel.turns H (p x) (D x) (positive x) (a x) (pol x) (g x) (L x))
    target accept pick sign answer

end
end OwfCommit.SenderMemoryCompile
