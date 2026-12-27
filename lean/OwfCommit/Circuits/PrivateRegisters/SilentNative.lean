import OwfCommit.Circuits.PrivateRegisters.Silent

/-!
# Rejection by the original verifier before compilation

The three source interfaces supply an action at a graph query. Outside
qubit dimensions this action is literally the disabled action, including
its retained state. The same holds after adding the statement register.
-/
namespace OwfCommit.PrivateDimension

open TranscriptCircuit (Subject)
open CircuitContinuation (idle idle_eq Equivalent)
open AdaptiveVerifierQuery (Query)
open ProverInstruments (Action State)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def nativeAction (A : Subject) (q : Query) : Action Message q.round.d :=
  match A with
  | .device D => D.denote.act q.round.size q.round.d q.encode
  | .adaptive V => V.verifier.act q
  | .fresh V => V.verifier.act q

theorem native_matches (A : Subject) (q : Query) :
    Equivalent (nativeAction A q) (A.target.denote.act q.round.size q.round.d q.encode) := by
  cases A with
  | device D => exact Equivalent.refl _
  | adaptive V => exact V.target_matches q
  | fresh V => exact V.target_matches q

theorem native_rejects (A : Subject) (q : Query) (bad : 2^Nat.clog 2 q.round.d ≠ q.round.d) :
    nativeAction A q = idle q.round.d := by
  cases A with
  | device D => exact idle_eq _ _ _ _ (device_rejects D _ _ _ bad)
  | adaptive V => exact V.unsupported q bad
  | fresh V => exact V.unsupported q bad

theorem native_padded (A : Subject) (x : Message) {d : ℕ}
    (bad : 2^Nat.clog 2 d ≠ d) (q : Query) (eq : q.round.d = d * StatementRegister.width x) :
    nativeAction A q = idle q.round.d :=
  native_rejects A q (by rw [eq]; exact mt (padded_power_iff x d).mp bad)

theorem nativeAction_inactiveVerifier (q : Query) : nativeAction inactiveVerifier q = idle q.round.d :=
  inactiveVerifier_action_eq_idle _ _ _

theorem native_same (A : Subject) (x : Message) {d : ℕ}
    (bad : 2^Nat.clog 2 d ≠ d) (q : Query) (eq : q.round.d = d * StatementRegister.width x) :
    nativeAction A q = nativeAction inactiveVerifier q :=
  (native_padded A x bad q eq).trans (nativeAction_inactiveVerifier q).symm

theorem native_run (A : Subject) (x : Message) {d : ℕ}
    (bad : 2^Nat.clog 2 d ≠ d) (q : Query) (eq : q.round.d = d * StatementRegister.width x)
    (ρ : State q.round.d) :
    (nativeAction A q).run ρ = PMF.pure none := by
  rw [native_same A x bad q eq]
  exact inactiveVerifier_run_none _ _ _ ρ

end
end OwfCommit.PrivateDimension
