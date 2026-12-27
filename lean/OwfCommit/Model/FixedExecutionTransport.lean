import OwfCommit.Model.FixedExecutionRun

/-! Removing the function-specific stopping rule from the execution model. -/
namespace OwfCommit.FixedExecutionTransport

open NativeSenderOpening ClassicalInteraction
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false

theorem opening (J : Interpreter) (efficient : BitProtocol → Prop)
    (live : BitProtocol → ℕ → Transcript → Bool) (P : BitProtocol)
    (u : J.Program) (n : ℕ) :
    (J.semantics efficient live).execution.openingTest P u n =
      test (J.circuit P u n) P n (live P n) := rfl

theorem compare (J : Interpreter) (efficient : BitProtocol → Prop) (P : BitProtocol)
    (R : PublicStop.Rule) (live : BitProtocol → ℕ → Transcript → Bool)
    (same : ∀ n, live P n = R.valid n)
    (reject : ∀ n t, R.valid n t = false → ∀ b w, P.verify n t b w = false)
    (u : J.Program) (n : ℕ) :
    ((J.semantics efficient (fun _ _ _ => true)).execution.openingTest P u n).signedGap P n =
      ((J.semantics efficient live).execution.openingTest P u n).signedGap P n := by
  rw [opening,opening,same n]
  exact (FixedExecutionRun.gap (J.circuit P u n) P n R (reject n)).symm

def gaps (J : Interpreter) (efficient : BitProtocol → Prop) (P : BitProtocol)
    (live : BitProtocol → ℕ → Transcript → Bool) (u : J.Program) (n : ℕ) : ℝ :=
  ((J.semantics efficient live).execution.openingTest P u n).signedGap P n

def small {α : Type} (g : α → ℕ → ℝ) : Prop :=
  ∀ a, Negligible (fun n => ENNReal.ofReal |g a n|)

theorem criterion (J : Interpreter) (efficient : BitProtocol → Prop) (P : BitProtocol)
    (live : BitProtocol → ℕ → Transcript → Bool) :
    CollapseBinding (J.semantics efficient live).execution P ↔
      small (gaps J efficient P live) := Iff.rfl

theorem from_same (J : Interpreter) (efficient : BitProtocol → Prop) (P : BitProtocol)
    (R : PublicStop.Rule) (live : BitProtocol → ℕ → Transcript → Bool)
    (same : ∀ n, live P n = R.valid n)
    (reject : ∀ n t, R.valid n t = false → ∀ b w, P.verify n t b w = false) :
    CollapseBinding (J.semantics efficient live).execution P →
    CollapseBinding (J.semantics efficient (fun _ _ _ => true)).execution P := by
  have e : gaps J efficient P (fun _ _ _ => true) = gaps J efficient P live := by
    funext u n
    exact compare J efficient P R live same reject u n
  rw [criterion,criterion,e]
  exact id

theorem postpone (J : Interpreter) (efficient : BitProtocol → Prop)
    (P : BitProtocol) (R : PublicStop.Rule) (live : BitProtocol → ℕ → Transcript → Bool)
    (same : ∀ n, live (R.protocol P) n = R.valid n) :
    CollapseBinding (J.semantics efficient live).execution (R.protocol P) →
    CollapseBinding (J.semantics efficient (fun _ _ _ => true)).execution (R.protocol P) := by
  apply from_same J efficient (R.protocol P) R live same
  intro n t bad b w
  change (R.valid n t && P.verify n t b w) = false
  rw [bad,Bool.false_and]

end

end OwfCommit.FixedExecutionTransport
