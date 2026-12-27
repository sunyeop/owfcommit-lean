import OwfCommit.Circuits.ControllerBounds.Short
import OwfCommit.Hashing.TargetReduction.Calibration

/-! Cofinal resource bounds on public inputs and a uniform choice of a public word of each permitted length. -/
namespace OwfCommit.ControllerBoundDomain

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin hiding size
open WordAlgorithmMul
open PublicHashKey (Index)
open IndexedWireHash (Code)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerTrial (supplied)
open ResponseSamplerWidth (suppliedCode)
open ResponseSamplerData (Access)
open TargetReductionSchedule (Num)
open GateArithmeticPacket (cat)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

private theorem growth {X : Type} {r n : X → ℕ} {u : X → Word}
    (fit : Fits r u) (N : Num r u n) : Poly r n := WordAlgorithmJoin.size fit N

open ResponseSamplerFlow (size message)

variable {F : NativeTargetHash.Family} (I : Index F) (C : Code I) {N : ℕ}

include C in
theorem later {L : Domain I N → ℕ} (h : Num size message L) :
    ∃ M, ∀ w : Domain I N, M ≤ size w → L w ≤ 2 ^ size w :=
  ControllerBoundShort.later (growth (TargetReductionCalibration.input I N C).1 h)

def onesInput (n : ℕ) (h : N ≤ n) : Domain I N := ⟨⟨n,fun _ => true⟩,h⟩

@[simp] theorem size_onesInput (n : ℕ) (h : N ≤ n) : size (onesInput I n h) = n := rfl

include C in
theorem access {X : Type} {r : X → ℕ} {u : X → Word}
    (n : X → ℕ) (h : ∀ x, N ≤ n x) (fit : Fits r u) (NCode : Num r u n) :
    Access size message r u (fun x => onesInput I (n x) (h x)) := by
  refine ⟨fit,growth fit NCode,?_⟩
  have W := WordAlgorithmWidth.invoke (suppliedCode C) fit NCode
  apply (cat fit NCode (cat fit (literal fit [false]) W)).output
  intro x
  simp [message,onesInput,NormalizationInput.wire,UniformInverter.inputWord,
    GateStream.unary,digits,ones,List.ofFn_const]

end
end OwfCommit.ControllerBoundDomain
