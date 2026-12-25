import V19FiniteProofShort
import V19TargetProofCalibration

/-! Cofinal resource bounds on public inputs and a uniform choice of a public word of each permitted length. -/
namespace OwfCommit.V19FiniteProofDomain

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin hiding size
open V19RoutineProofMul
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofTrial (supplied)
open V19ResponderProofWidth (suppliedCode)
open V19ResponderProofData (Access)
open V19TargetProofSchedule (Num)
open V19CircuitProofPacket (cat)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

private theorem growth {X : Type} {r n : X → ℕ} {u : X → Word}
    (fit : Fits r u) (N : Num r u n) : Poly r n := V19RoutineProofJoin.size fit N

open V19ResponderProofFlow (size message)

variable {F : NativeTargetHash.Family} (I : Index F) (C : Code I) {N : ℕ}

include C in
theorem later {L : Domain I N → ℕ} (h : Num size message L) :
    ∃ M, ∀ w : Domain I N, M ≤ size w → L w ≤ 2 ^ size w :=
  V19FiniteProofShort.later (growth (V19TargetProofCalibration.input I N C).1 h)

def dummy (n : ℕ) (h : N ≤ n) : Domain I N := ⟨⟨n,fun _ => true⟩,h⟩

@[simp] theorem size_dummy (n : ℕ) (h : N ≤ n) : size (dummy I n h) = n := rfl

include C in
theorem access {X : Type} {r : X → ℕ} {u : X → Word}
    (n : X → ℕ) (h : ∀ x, N ≤ n x) (fit : Fits r u) (NCode : Num r u n) :
    Access size message r u (fun x => dummy I (n x) (h x)) := by
  refine ⟨fit,growth fit NCode,?_⟩
  have W := V19RoutineProofWidth.invoke (suppliedCode C) fit NCode
  apply (cat fit NCode (cat fit (literal fit [false]) W)).output
  intro x
  simp [message,dummy,V19PadProofInput.wire,V19UniformInverter.inputWord,
    V19GateStream.unary,digits,ones,List.ofFn_const]

end
end OwfCommit.V19FiniteProofDomain
