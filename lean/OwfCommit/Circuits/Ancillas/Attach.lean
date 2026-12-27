import OwfCommit.Circuits.Ancillas.Swap
import OwfCommit.Circuits.Ancillas.LogDefs
import OwfCommit.Circuits.Ancillas.NativeMatrix
import OwfCommit.Circuits.Transcript.ActionMatrix

/-!
# One call with a fresh work suffix and a persistent log

Both calls return the very same work outcome. Each Kraus column of the
wider call also writes the designated XOR mask into the log register,
including when the original call represents a rejected load.
-/
namespace OwfCommit.FreshAncilla.Simple

open Matrix ClassicalInteraction
open AdaptiveVerifier (transport transport_equiv)
open CircuitContinuation (Equivalent)
open CircuitModel (Interface)
open CircuitOracle (addBits)
open TranscriptBridge (attach)
open TranscriptCircuit (Attaches column_attach index index_report index_branch pair_cast)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 3100

variable {q d r : ℕ} (A : Simple q) (b : ℕ) (le : A.work ≤ b) (mask : Bits b)

local notation "T" => A.logged b le mask

theorem logged_branch (u : Fin (2^A.work)) (a : Fin (2^b)) (ρ : JointOperator (2^q) r) :
    (transport (Nat.pow_add 2 q b) (T).run).instrument.branch
      (index (S := (T).run) (Nat.pow_add 2 q b) ((T).outcome u)) (attach a ρ) =
    attach (addBits mask a) (A.run.instrument.branch (A.outcome u) ρ) := by
  rw [index_branch,A.branch]
  let _ : Unique (Fin ((T).run.instrument.rank ((T).outcome u))) :=
    (inferInstance : Unique (Fin 1))
  rw [Fintype.sum_unique]
  apply column_attach
  intro i j c
  rw [Matrix.submatrix_apply,pair_cast,pair_cast]
  rw [kraus]
  exact logged_entry q A.work b le A.gates mask i j c a u 0

theorem attaches :
    Attaches A.run (transport (Nat.pow_add 2 q b) (T).run) (addBits mask) := by
  apply Attaches.of_index (index (S := (T).run) (Nat.pow_add 2 q b))
  · intro i
    exact index_report _ (T).run i
  · intro r i a ρ
    obtain ⟨u,rfl⟩ := A.outcome.surjective i
    exact A.logged_branch b le mask u a ρ

theorem attaches_calls {I J : Interface} {n k : ℕ} {x y : Message}
    (dim : 2^q = d) (wide : 2^(q+b) = d*2^b)
    (left : Equivalent A.run (I.act n (2^q) x))
    (right : Equivalent (T).run (J.act k (2^(q+b)) y)) :
    Attaches (I.act n d x) (J.act k (d*2^b) y) (addBits mask) := by
  subst d
  exact Attaches.right (Attaches.left (A.attaches b le mask) left)
    (transport_equiv wide _ J k y right)

end
end OwfCommit.FreshAncilla.Simple
