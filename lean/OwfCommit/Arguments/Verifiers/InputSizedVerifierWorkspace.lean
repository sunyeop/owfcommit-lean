import OwfCommit.Arguments.Verifiers.InputSizedVerifier
import OwfCommit.Circuits.AdaptiveControl.AdaptiveRoundWorkspace

/-! Statistical simulation with polynomial workspace for verifiers whose
fixed tables are clocked in the round input size. -/
namespace OwfCommit.InputSizedVerifier

open ClassicalInteraction GuessCircuitCost VerifiedSimulation ArgumentReduction
open AdaptiveVerifierProgram (Program)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def idealRound (A : Program) (P : BitProtocol) (J : Round) : RewindCircuit.Circuit J.d :=
  AdaptiveRoundWorkspace.idealRound (reclock A J.size) P J

theorem matched (A : Program) (P : BitProtocol) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (idealRound A P J).matchedOutput (jointToOperator ρ) =
      jointToOperator ((native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ) :=
  AdaptiveRoundWorkspace.matched (reclock A J.size) P J ρ

private theorem budget_le (A : Program) (P : BitProtocol) (J : Round) :
    AdaptiveMatchedWidth.budget (reclock A J.size) P J.n J.h J.d + 1 ≤
      (AdaptiveMatchedWidth.budget SenderMachine.silent P J.n J.h J.d + 1) *
        (A.gates.fuel J.size + 1) := by
  unfold AdaptiveMatchedWidth.budget
  rw [gate_fuel]
  have one : SenderMachine.silent.gates.fuel J.n = 1 := by
    simp [SenderMachine.silent,SenderMachine.haltMachine,UniformWordMachine.Machine.fuel]
  rw [one,Nat.mul_one]
  let r := 1 + J.n*Nat.clog 2 J.h.factorial + 2*MatrixGuess.entries J.h*P.senderCoins J.n +
    Nat.clog 2 J.d + 1
  let calls := AdaptivePathRegister.verifierCalls P J.n J.h
  let t := A.gates.fuel J.size
  have left : 1 + J.n*Nat.clog 2 J.h.factorial + 2*MatrixGuess.entries J.h*P.senderCoins J.n +
      calls*t + Nat.clog 2 J.d + 1 = r+calls*t := by dsimp [r]; omega
  have right : 1 + J.n*Nat.clog 2 J.h.factorial + 2*MatrixGuess.entries J.h*P.senderCoins J.n +
      calls + Nat.clog 2 J.d + 1 = r+calls := by dsimp [r]; omega
  rw [left,right,Nat.add_mul]
  have plain : r ≤ r*(t+1) := by rw [Nat.mul_succ]; exact Nat.le_add_left _ _
  have gated : calls*t ≤ calls*(t+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact Nat.add_le_add plain gated

/-- The fine record and one match flag grow polynomially in the security
parameter, graph size, and number of retained private qubits. -/
theorem workspace_polynomial (A : Program) (P : BitProtocol)
    (rounds : HonestArgumentCost.Polynomial P.rounds) (coins : HonestArgumentCost.Polynomial P.senderCoins) :
    ∃ c k : ℕ, ∀ J : Round, Nat.clog 2 (idealRound A P J).workspace ≤ c*(J.size+1)^k := by
  obtain ⟨c,k,bound⟩ := AdaptiveMatchedWidth.budget_round_polynomial SenderMachine.silent P rounds coins
  refine ⟨c*(A.gates.coefficient+1),k+A.gates.degree,fun J => ?_⟩
  have gate : A.gates.fuel J.size+1 ≤ (A.gates.coefficient+1)*(J.size+1)^A.gates.degree := by
    simp only [UniformWordMachine.Machine.fuel,Nat.add_mul,one_mul]
    have one : 0 < (J.size+1)^A.gates.degree := by positivity
    omega
  calc
    Nat.clog 2 (idealRound A P J).workspace ≤
        AdaptiveMatchedWidth.budget (reclock A J.size) P J.n J.h J.d+1 :=
      AdaptiveRoundWorkspace.bits_le (reclock A J.size) P J
    _ ≤ (AdaptiveMatchedWidth.budget SenderMachine.silent P J.n J.h J.d+1) *
        (A.gates.fuel J.size+1) := budget_le A P J
    _ ≤ (c*(J.size+1)^k)*((A.gates.coefficient+1)*(J.size+1)^A.gates.degree) :=
      Nat.mul_le_mul (bound J) gate
    _ = c*(A.gates.coefficient+1)*(J.size+1)^(k+A.gates.degree) := by rw [pow_add]; ring

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)
local notation "P" => PublicTheorem.protocol I.wire f
local notation "N" => compactPrograms I f
local notation "codec" => TrafficCalendar.codec I.wire f
local notation "incoming" => TrafficArgument.incoming I f

def dilation : ((N).toWire codec incoming).FaithfulDilation where
  round A Q n h graph d i := idealRound A Q ⟨n,h,graph,d,i⟩
  matched A Q n h graph d i r ρ := by
    rw [compact_matched I f A Q ⟨n,h,graph,d,i⟩]
    exact matched A Q ⟨n,h,graph,d,i⟩ (r := r) ρ

open private OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial from OwfCommit.Arguments.HonestArgumentCost

theorem simulation {K R} (D : WitnessPreservingReduction K R)
    (hash : HonestArgumentCost.Polynomial F.input)
    (image : HonestArgumentCost.Polynomial d) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model D ((N).withSimulator codec incoming (dilation I f)).schedule.model)
        P ((N).withSimulator codec incoming (dilation I f)).compile ∧
      ∀ A : Program, ∃ c k : ℕ, ∀ J : Round,
        Nat.clog 2 (((dilation I f).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  have hide := PublicHiding.statisticallyHiding BindingModelAdequacy.allTests I.wire f
  refine ⟨CompactVerifier.secureWith codec incoming N (B := BindingModelAdequacy.allTests) hide D (dilation I f),?_⟩
  intro A
  obtain ⟨rounds,coins⟩ := OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial I.wire f hash image
  exact workspace_polynomial A P rounds coins

end
end OwfCommit.InputSizedVerifier
