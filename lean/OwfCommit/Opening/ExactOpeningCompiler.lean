import OwfCommit.Model.SenderMachine
import OwfCommit.Opening.UniformOpeningReduction
import OwfCommit.Arguments.HonestArgumentCost

/-! Exact implementations of the NP opening reduction need no precision
parameter. Their word lengths come from the fixed sender's clock. -/
namespace OwfCommit.ExactOpeningCompiler
open ArgumentReduction ClassicalInteraction Filter SharedOpeningProgram
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
local notation "proto" => PublicTheorem.protocol key f

/-- Each pair of prover machines has a single opening program across all
lengths. Its source is the actual binary opening reduction. -/
def Implements : Prop := ∀ A : Program R, ∃ u : SenderMachine.Program, ∀ᶠ n in atTop,
  Nonempty (NativeSenderEncoding.Encoding (UniformOpeningReduction.binarySource D key f A n)
    (SenderMachine.interpreter.circuit proto u n))

open private OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial from OwfCommit.Arguments.HonestArgumentCost

theorem work_polynomial {P : BitProtocol} (rounds : HonestArgumentCost.Polynomial P.rounds)
    (u : SenderMachine.Program) : ∃ degree : ℕ, ∀ᶠ n in atTop,
      (SenderMachine.budget P u n).work (P.rounds n) ≤ (n+1)^degree := by
  obtain ⟨a,k,h⟩ := rounds
  let b := (a+3)*u.gates.coefficient
  refine ⟨k+u.gates.degree+1,?_⟩
  filter_upwards [eventually_ge_atTop b] with n large
  have one : 1 ≤ (n+1)^k := Nat.one_le_pow _ _ (by omega)
  have inc : P.rounds n+3 ≤ (a+3)*(n+1)^k := by
    rw [add_mul]
    exact Nat.add_le_add (h n) (by omega)
  rw [SenderMachine.budget_work]
  change (P.rounds n+3)*(u.gates.coefficient*(n+1)^u.gates.degree) ≤ _
  calc
    _ ≤ ((a+3)*(n+1)^k)*(u.gates.coefficient*(n+1)^u.gates.degree) := Nat.mul_le_mul_right _ inc
    _ = b*(n+1)^(k+u.gates.degree) := by dsimp only [b]; rw [pow_add]; ring
    _ ≤ (n+1)*(n+1)^(k+u.gates.degree) := Nat.mul_le_mul_right _ (large.trans (Nat.le_succ n))
    _ = _ := by rw [pow_succ,Nat.mul_comm]

def reduction (hash : HonestArgumentCost.Polynomial F.input) (image : HonestArgumentCost.Polynomial d)
    (code : Implements D key f) :
    UniformOpeningReduction.Reduction D key f SenderMachine.describe where
  program A _ := Classical.choose (code A)
  certifies A precision := by
    let u := Classical.choose (code A)
    have encoded := Classical.choose_spec (code A)
    obtain ⟨k,bound⟩ := work_polynomial (OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial key f hash image).1 u
    refine ⟨k,?_⟩
    filter_upwards [bound,encoded] with n size same
    refine ⟨SenderMachine.budget proto u n,?_,size,?_⟩
    · rw [SenderMachine.ideal_eq_actual]
      exact same
    · exact (PublicModelAsymptotic.inverse_pos ..).le

end
end OwfCommit.ExactOpeningCompiler
