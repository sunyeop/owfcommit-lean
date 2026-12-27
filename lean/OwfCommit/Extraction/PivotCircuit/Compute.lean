import OwfCommit.Extraction.PivotCircuit.Controller
import OwfCommit.Opening.SenderCircuit.Observer

/-! Uniform classical controller for the actual registered sender. Both
public validity tests run on the full transcript with its new exchange. -/
namespace OwfCommit.PivotCircuitCompute

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmBit (byBit uniformBits)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (natLt iteWord)
open WordAlgorithmHistory (History)
open HonestImplementationBits (both)
open HonestImplementationCases (Bit)
open WordAlgorithmEqual (words)
open GateArithmeticPacket (cat)
open SenderMachine (Program)
open UniformWordMachine (Machine)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open CoherentSimulationStage (ComputesPlan)
open CoherentSimulationMachine (emitRequest emitAnswer)
open PivotCircuitResponse (Report msg ctrl extend accepts positive proceed nextRequest obs)
open PivotCircuitController (initial second first j challenge score command response schedule ready)
open PivotCircuitView
open SenderCircuitObserver (encode)
open VerifierInputList (Commands)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

section Reports

variable {X : Type} {rate : X → ℕ} {source : X → Word} (o : X → Report)

theorem parts (F : Fits rate source) (E : Computes rate source (fun x => encode (o x))) :
    Bit rate source (fun x => (o x).isSome) ∧
    Computes rate source (fun x => msg (o x)) ∧ Computes rate source (fun x => ctrl (o x)) := by
  have D := WordAlgorithmSlice.drop F E (number F 1)
  have V := WordAlgorithmScan.read F D
  refine ⟨(VerifierInputField.first F E).output ?_, V.1.output ?_, V.2.1.output ?_⟩
  · intro x
    change [VerifierInputField.flag (encode (o x))] = [(o x).isSome]
    rcases o x with _ | ⟨a,b⟩ <;> rfl
  · intro x
    rcases o x with _ | ⟨a,b⟩
    · rfl
    · exact WordAlgorithmScan.left a b
  · intro x
    rcases o x with _ | ⟨a,b⟩
    · rfl
    · exact WordAlgorithmScan.right a b

end Reports

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

local notation "live" => (ExchangeGrammar.rule I.wire f).valid

include hf C W in
theorem compute : Computes (@r A) u (response P live) := by
  have H := fits A
  have E := decoded A
  have J : Computes (@r A) u (digits j) := plus H E.O (times H (number H 2) E.P)
  have R : Computes (@r A) u challenge :=
    cat H (uniformBits H E.P false) (cat H (literal H [true]) E.X)
  have start : Commands (@r A) u initial := (SenderCircuitCode.send A H E.N J E.T E.C).2.1
  have seen : Computes (@r A) u (fun z => encode (first P z)) :=
    SenderCircuitObserver.report P A slot₀ H E.N J E.T E.C E.Y
  obtain ⟨a,m,c⟩ := parts (first P) H seen
  have empty : Bit (@r A) u (fun z => (msg (first P z)).isEmpty) := by
    apply (words H m (literal H [])).output
    intro z
    change [decide (msg (first P z) = [])] = [(msg (first P z)).isEmpty]
    cases msg (first P z) <;> rfl
  let mid := fun z : View A => extend z.f.t (challenge z) (first P z)
  have T : History (@r A) u mid :=
    WordAlgorithmHistory.concat H E.T (WordAlgorithmHistory.singleton H m R)
  have proceedOK : Bit (@r A) u (fun z => proceed (live z.f.n) z.f.t (challenge z) (first P z)) :=
    both H (both H a empty) (HonestImplementationStop.valid hf C W H E.N T)
  have J' := plus H J (number H 1)
  have stage := (SenderCircuitCode.send A H E.N J' T c).2.1
  have gated : Commands (@r A) u (second P live) := by
    have Z : Commands (@r A) u (fun _ => []) := literal H [false]
    apply (byBit H proceedOK stage Z).output
    intro z
    unfold second nextRequest
    split <;> rfl
  have cmd : Commands (@r A) u (command P live) := by
    apply (iteWord H (natLt H E.L (number H 1)) start gated).output
    intro z
    unfold command
    split <;> rfl
  let last := fun z : View A => obs P A z.f.n (j z+1) (mid z) (ctrl (first P z)) (slot₁ z)
  have seen' : Computes (@r A) u (fun z => encode (last z)) :=
    SenderCircuitObserver.report P A slot₁ H E.N J' T c E.Z
  obtain ⟨a',m',_⟩ := parts last H seen'
  have bit : Bit (@r A) u (fun z => decide (msg (last z) = [true])) :=
    words H m' (literal H [true])
  have T' : History (@r A) u (fun z => extend (mid z) [] (last z)) :=
    WordAlgorithmHistory.concat H T (WordAlgorithmHistory.singleton H m' (literal H []))
  have ans : Bit (@r A) u (score P live) :=
    both H proceedOK (both H (both H a' bit) (HonestImplementationStop.valid hf C W H E.N T'))
  exact iteWord H (natLt H E.L (number H 2))
    (emitRequest B H E.M E.K cmd) (emitAnswer B H E.M E.K ans)

include hf C W in
theorem uniform :
    ∃ M : Machine, ∀ fields, ComputesPlan (setup A fields) M (schedule P live A fields) := by
  obtain ⟨M,ok⟩ := GateArithmeticEmit.release (fits A) (compute hf C W P A)
  exact ⟨M,ready P live M ok⟩

end
end OwfCommit.PivotCircuitCompute
