import OwfCommit.Circuits.PrivateRegisters.RoundBase
import OwfCommit.Circuits.Transcript.Subject
import OwfCommit.Circuits.Transcript.QueryShift

/-!
# Disabled queries outside the qubit dimensions

Multiplication by the dimension of the statement register preserves
the power-of-two test, including on dimension zero. Every device then
rejects unsupported requests before executing gates. A fixed pair of
immediately halting stack machines implements the same rejection on
every request, independently of dimension and contents.
-/
namespace OwfCommit.PrivateDimension

open FrontierCircuit (Device)
open CircuitModel (Interface Network machine)
open TranscriptCircuit (Subject)
open CircuitContinuation (idle idle_eq)
open AdaptiveVerifierQuery (Query)
open ProverInstruments (State)
open private OwfCommit.TranscriptCircuit.log_shift from OwfCommit.Circuits.Transcript.QueryShift

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
set_option maxRecDepth 2500

theorem extension_power_iff (d b : ℕ) :
    2^Nat.clog 2 (d * 2^b) = d * 2^b ↔ 2^Nat.clog 2 d = d := by
  by_cases h : d = 0
  · rw [h,Nat.zero_mul]
  have shift : Nat.clog 2 (d * 2^b) = Nat.clog 2 d + b :=
    OwfCommit.TranscriptCircuit.log_shift b 0 (Nat.pos_of_ne_zero h) (by decide)
  rw [shift,pow_add]
  exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^b),fun e => congrArg (· * 2^b) e⟩

theorem padded_power_iff (x : Message) (d : ℕ) :
    2^Nat.clog 2 (d * StatementRegister.width x) = d * StatementRegister.width x ↔
      2^Nat.clog 2 d = d := by
  rw [StatementRegister.width_eq_pow]
  exact extension_power_iff _ _

theorem device_rejects (D : Device) (n d : ℕ) (z : Message)
    (bad : 2^Nat.clog 2 d ≠ d) : D.denote.load n d z = none := by
  change FrontierCircuit.Ports.call _ _ _ = none
  rw [FrontierCircuit.Ports.call_eq]
  exact AdaptiveVerifier.invalid_dimension _ _ _ bad

theorem unsupported_dim (A : Subject) {d : ℕ} (bad : 2^Nat.clog 2 d ≠ d) :
    Stops A.target.denote d := by
  intro q hd
  exact device_rejects _ _ _ _ (hd.symm ▸ bad)

theorem unsupported (A : Subject) (x : Message) {d : ℕ} (bad : 2^Nat.clog 2 d ≠ d) :
    Stops A.target.denote (d * StatementRegister.width x) :=
  unsupported_dim A (mt (padded_power_iff x d).mp bad)

/-- No gate or observer advice is needed. The gate printer halts with
the empty output, which cannot be a valid packet at any dimension. -/
def inactiveVerifier : Subject := .device (Device.ofNetwork (Network.ofHardware SenderMachine.silent))

theorem inactiveVerifier_load_none (n d : ℕ) (z : Message) : inactiveVerifier.target.denote.load n d z = none := by
  change (Device.ofNetwork (Network.ofHardware SenderMachine.silent)).denote.load n d z = none
  rw [Device.hardware]
  rfl

theorem inactiveVerifier_stops (d : ℕ) : Stops inactiveVerifier.target.denote d :=
  fun _ _ => inactiveVerifier_load_none _ _ _

theorem inactiveVerifier_action_eq_idle (n d : ℕ) (z : Message) :
    inactiveVerifier.target.denote.act n d z = idle d :=
  idle_eq _ _ _ _ (inactiveVerifier_load_none n d z)

theorem inactiveVerifier_run_none (n d : ℕ) (z : Message) (ρ : State d) :
    (inactiveVerifier.target.denote.act n d z).run ρ = PMF.pure none :=
  Interface.act_invalid _ _ _ _ (inactiveVerifier_load_none n d z) ρ

theorem unsupported_action (A : Subject) (x : Message) {d : ℕ}
    (bad : 2^Nat.clog 2 d ≠ d) (q : Query) (eq : q.round.d = d * StatementRegister.width x) :
    A.target.denote.act q.round.size q.round.d q.encode = idle q.round.d :=
  idle_eq _ _ _ _ (unsupported A x bad q eq)

theorem unsupported_run (A : Subject) (x : Message) {d : ℕ}
    (bad : 2^Nat.clog 2 d ≠ d) (q : Query) (eq : q.round.d = d * StatementRegister.width x)
    (ρ : State q.round.d) :
    (A.target.denote.act q.round.size q.round.d q.encode).run ρ = PMF.pure none :=
  Interface.act_invalid _ _ _ _ (unsupported A x bad q eq) ρ

end
end OwfCommit.PrivateDimension
