import V19PivotProofController
import V19SendProofObserver

/-! Uniform classical controller for the actual registered sender. Both
public validity tests run on the full transcript with its new exchange. -/
namespace OwfCommit.V19PivotProofCompute

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofBit (byBit uniformBits)
open V19RoutineProofRelease (literal)
open V19RoutineProofPredicate (natLt iteWord)
open V19RoutineProofHistory (History)
open V19HonestProofBits (both)
open V19HonestProofCases (Bit)
open V19RoutineProofEqual (words)
open V19CircuitProofPacket (cat)
open V19UniformSender (Program)
open V19UniformWordMachine (Machine)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19CoherentProofStage (ComputesPlan)
open V19CoherentProofMachine (emitRequest emitAnswer)
open V19PivotProofResponse (Report msg ctrl extend accepts positive proceed nextRequest obs)
open V19PivotProofController (initial second first j challenge score command response schedule ready)
open V19PivotProofView
open V19SendProofObserver (encode)
open V19DecodeProofList (Commands)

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
  have D := V19RoutineProofSlice.drop F E (number F 1)
  have V := V19RoutineProofScan.read F D
  refine ⟨(V19DecodeProofField.first F E).output ?_, V.1.output ?_, V.2.1.output ?_⟩
  · intro x
    change [V19DecodeProofField.flag (encode (o x))] = [(o x).isSome]
    rcases o x with _ | ⟨a,b⟩ <;> rfl
  · intro x
    rcases o x with _ | ⟨a,b⟩
    · rfl
    · exact V19RoutineProofScan.left a b
  · intro x
    rcases o x with _ | ⟨a,b⟩
    · rfl
    · exact V19RoutineProofScan.right a b

end Reports

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

local notation "live" => (V19Abort.rule I.wire f).valid

include hf C W in
theorem compute : Computes (@r A) u (response P live) := by
  have H := fits A
  have E := decoded A
  have J : Computes (@r A) u (digits j) := plus H E.O (times H (number H 2) E.P)
  have R : Computes (@r A) u challenge :=
    cat H (uniformBits H E.P false) (cat H (literal H [true]) E.X)
  have start : Commands (@r A) u initial := (V19SendProofCode.send A H E.N J E.T E.C).2.1
  have seen : Computes (@r A) u (fun z => encode (first P z)) :=
    V19SendProofObserver.report P A slot₀ H E.N J E.T E.C E.Y
  obtain ⟨a,m,c⟩ := parts (first P) H seen
  have empty : Bit (@r A) u (fun z => (msg (first P z)).isEmpty) := by
    apply (words H m (literal H [])).output
    intro z
    change [decide (msg (first P z) = [])] = [(msg (first P z)).isEmpty]
    cases msg (first P z) <;> rfl
  let mid := fun z : View A => extend z.f.t (challenge z) (first P z)
  have T : History (@r A) u mid :=
    V19RoutineProofHistory.concat H E.T (V19RoutineProofHistory.singleton H m R)
  have proceedOK : Bit (@r A) u (fun z => proceed (live z.f.n) z.f.t (challenge z) (first P z)) :=
    both H (both H a empty) (V19HonestProofStop.valid hf C W H E.N T)
  have J' := plus H J (number H 1)
  have stage := (V19SendProofCode.send A H E.N J' T c).2.1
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
    V19SendProofObserver.report P A slot₁ H E.N J' T c E.Z
  obtain ⟨a',m',_⟩ := parts last H seen'
  have bit : Bit (@r A) u (fun z => decide (msg (last z) = [true])) :=
    words H m' (literal H [true])
  have T' : History (@r A) u (fun z => extend (mid z) [] (last z)) :=
    V19RoutineProofHistory.concat H T (V19RoutineProofHistory.singleton H m' (literal H []))
  have ans : Bit (@r A) u (score P live) :=
    both H proceedOK (both H (both H a' bit) (V19HonestProofStop.valid hf C W H E.N T'))
  exact iteWord H (natLt H E.L (number H 2))
    (emitRequest B H E.M E.K cmd) (emitAnswer B H E.M E.K ans)

include hf C W in
theorem uniform :
    ∃ M : Machine, ∀ fields, ComputesPlan (setup A fields) M (schedule P live A fields) := by
  obtain ⟨M,ok⟩ := V19CircuitProofEmit.release (fits A) (compute hf C W P A)
  exact ⟨M,ready P live M ok⟩

end
end OwfCommit.V19PivotProofCompute
