import OwfCommit.Extraction.PivotCircuit.Emit
import OwfCommit.Extraction.PivotCircuit.Compute
import OwfCommit.Circuits.RowOperators.Basic

/-! Native row queries and their uniform compilation. One machine works
at every security parameter, position, transcript, and classical control. -/
namespace OwfCommit.PivotCircuit

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmHistory (History)
open SenderMachine (Program)
open UniformWordMachine (Machine)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open CoherentSimulationStage (ComputesPlan)
open PivotCircuitController (schedule)
open PivotCircuitView (setup Fields mem cap header header_code)
open PivotCircuitNative (slots native)
open VerifierInputList (Commands)
open GateStream (rawStep)
open RowOperator (word)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

local notation "live" => (ExchangeGrammar.rule I.wire f).valid

def machine := Classical.choose (PivotCircuitCompute.uniform hf C W P A)

theorem correct (z : Fields) :
    ComputesPlan (setup A z) (machine hf C W P A) (schedule P live A z) :=
  Classical.choose_spec (PivotCircuitCompute.uniform hf C W P A) z

def size (z : Fields) := slots A z.n z.w (header A z) (machine hf C W P A)

def row (z : Fields) :=
  CHVCoherentRow.rowProgram (SenderMachine.interpreter.circuit P A z.n)
    (live z.n) z.offset z.pos z.w (z.t,z.ctrl)

def prep (z : Fields) :
    RowOperatorSpec.Setup (row (I := I) (f := f) P A z) (mem A z) (size hf C W P A z) :=
  native P A z.n (live z.n) z.offset z.pos z.w (z.t,z.ctrl) (header A z)
    (machine hf C W P A) (correct hf C W P A z)

variable {X : Type} {r : X → ℕ} {u : X → Word} (z : X → Fields)
  (input : Fits r u) (N : Computes r u (digits fun x => (z x).n))
  (O : Computes r u (digits fun x => (z x).offset))
  (L : Computes r u (digits fun x => (z x).pos))
  (B : Computes r u (digits fun x => (z x).w)) (T : History r u (fun x => (z x).t))
  (D : Computes r u (fun x => (z x).ctrl))

include input N O L B T D

theorem uniform :
    Computes r u (digits fun x => size hf C W P A (z x)) ∧
    Commands r u (fun x => (word (prep hf C W P A (z x))).map rawStep) := by
  have Q := (SenderCircuitCode.initial A input N).1
  have K := GateArithmeticEmit.clock input N A.gates
  have H := header_code A z input N O L B Q K T D
  have S := PivotCircuitEmit.slots (machine hf C W P A) input Q K B H
  refine ⟨S, ?_⟩
  exact RowOperator.commands (fun x => prep hf C W P A (z x)) input Q S B
    (PivotCircuitEmit.tag (machine hf C W P A) input Q K B H)
    (PivotCircuitEmit.commands (machine hf C W P A) input Q K B H)

end
end OwfCommit.PivotCircuit
