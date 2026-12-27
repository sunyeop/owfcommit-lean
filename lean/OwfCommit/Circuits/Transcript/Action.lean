import OwfCommit.Circuits.Transcript.ActionMatrix
import OwfCommit.Circuits.Transcript.Pad

/-!
# Every history of the widened adaptive program

The original action and the widened action report the same value on
each actual history. The widened circuit updates the suffix by XOR and
leaves the entire conditional joint operator unchanged otherwise.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction Matrix ProverInstruments
open AdaptiveVerifier (transport)
open CircuitDefer (action path Program Valid)
open CircuitOracle (addBits add_bits)
open CircuitContinuation (Report)
open FiniteGateSet (basis)
open TranscriptBridge (attach)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
set_option maxRecDepth 2700

variable {q s d r : ℕ} (b : ℕ) (A : Program q s) (mask : Bits b) (ok : Valid A)
    (t : Bits s → Report)

/-- Physical coordinates of the widened action at every history. -/
theorem action_log_branch (i : Fin (2^s)) (a : Fin (2^b)) (ρ : JointOperator (2^q) r) :
    let T := action (log b A mask) (log_valid b A mask ok) t
    (transport (Nat.pow_add 2 q b) T).instrument.branch
      (index (S := T) (Nat.pow_add 2 q b) i) (attach a ρ) =
    attach (addBits mask a) ((action A ok t).instrument.branch i ρ) := by
  intro T
  rw [index_branch]
  simp only [T,action,Instrument.branch,Finset.univ_unique,Finset.sum_singleton]
  apply column_attach
  intro u v c
  rw [Matrix.submatrix_apply,pair_cast,pair_cast]
  exact path_log b A mask ((basis s).symm i) u v c a

theorem action_log :
    Attaches (action A ok t)
      (transport (Nat.pow_add 2 q b) (action (log b A mask) (log_valid b A mask ok) t))
      (addBits mask) := by
  let T := action (log b A mask) (log_valid b A mask ok) t
  apply Attaches.of_index (index (S := T) (Nat.pow_add 2 q b))
  · exact fun i => index_report _ T i
  · exact fun i a ρ => action_log_branch b A mask ok t i a ρ

theorem action_log_dim (dim : 2^q = d) (wide : 2^(q+b) = d*2^b) :
    Attaches (transport dim (action A ok t))
      (transport wide (action (log b A mask) (log_valid b A mask ok) t))
      (addBits mask) := by
  subst d
  exact action_log b A mask ok t

theorem blank_update : addBits (fun _ : Fin b => false) = (id : Fin (2^b) → Fin (2^b)) := by
  funext a
  obtain ⟨w,rfl⟩ := (basis b).surjective a
  simp [add_bits]

theorem action_blank_dim (dim : 2^q = d) (wide : 2^(q+b) = d*2^b) :
    Attaches (transport dim (action A ok t))
      (transport wide (action (log b A (fun _ => false))
        (log_valid b A (fun _ => false) ok) t)) id :=
  Attaches.congr (action_log_dim b A _ ok t dim wide) (blank_update b)

end
end OwfCommit.TranscriptCircuit
