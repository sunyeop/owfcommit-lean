import V19PivotProofEmit
import V19PivotProofCompute
import V19RowProof

/-! Native row queries and their uniform compilation. One machine works
at every security parameter, position, transcript, and classical control. -/
namespace OwfCommit.V19PivotProof

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofHistory (History)
open V19UniformSender (Program)
open V19UniformWordMachine (Machine)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19CoherentProofStage (ComputesPlan)
open V19PivotProofController (schedule)
open V19PivotProofView (setup Fields mem cap header header_code)
open V19PivotProofNative (slots native)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open V19RowProof (word)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

local notation "live" => (V19Abort.rule I.wire f).valid

def machine := Classical.choose (V19PivotProofCompute.uniform hf C W P A)

theorem correct (z : Fields) :
    ComputesPlan (setup A z) (machine hf C W P A) (schedule P live A z) :=
  Classical.choose_spec (V19PivotProofCompute.uniform hf C W P A) z

def size (z : Fields) := slots A z.n z.w (header A z) (machine hf C W P A)

def row (z : Fields) :=
  V19CHVCoherentRow.rowProgram (V19UniformSender.interpreter.circuit P A z.n)
    (live z.n) z.offset z.pos z.w (z.t,z.ctrl)

def prep (z : Fields) :
    V19RowProofSpec.Setup (row (I := I) (f := f) P A z) (mem A z) (size hf C W P A z) :=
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
  have Q := (V19SendProofCode.initial A input N).1
  have K := V19CircuitProofEmit.clock input N A.gates
  have H := header_code A z input N O L B Q K T D
  have S := V19PivotProofEmit.slots (machine hf C W P A) input Q K B H
  refine ⟨S, ?_⟩
  exact V19RowProof.commands (fun x => prep hf C W P A (z x)) input Q S B
    (V19PivotProofEmit.tag (machine hf C W P A) input Q K B H)
    (V19PivotProofEmit.commands (machine hf C W P A) input Q K B H)

end
end OwfCommit.V19PivotProof
