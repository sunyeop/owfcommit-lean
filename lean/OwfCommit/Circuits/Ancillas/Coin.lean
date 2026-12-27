import OwfCommit.Circuits.Ancillas.CoinOld
import OwfCommit.Circuits.Ancillas.CoinAction

/-!
# A one-qubit separation at private dimension one

A verifier with no private qubits and no work qubits has a deterministic
report even with arbitrary classical records and a deterministic reader. One
work qubit suffices to generate a fair bit while leaving the private
dimension unchanged.
-/
namespace OwfCommit.FreshAncilla.Coin

open ClassicalInteraction ProverInstruments Matrix
open CircuitDefer (Program Valid selected)
open CircuitContinuation (Report After follow Equivalent)
open FiniteGateSet (basis)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2600

theorem label_injective : Function.Injective label := by
  intro b c h
  simpa [label] using h

theorem report_probability (b : Bool) (ρ : State 1) :
    (((coin.outcomeLaw ρ).map coin.report) (label b)).toReal = 1/2 := by
  rw [PMF.map_apply,tsum_eq_single (index b)]
  · rw [coin_report,ite_eq_left rfl]
    exact coin_probability b ρ
  · intro i ne
    have miss : label b ≠ coin.report i := by
      intro eq
      rw [← index_value i,coin_report] at eq
      exact ne ((index_value i).symm.trans (congrArg index (label_injective eq).symm))
    exact ite_eq_right miss

/--
Each report passes half of the joint input operator to its continuation,
including any reference system.
-/
theorem coin_follows {r : ℕ} (K : After 1 r) (ρ : JointOperator 1 r) :
    follow coin K ρ = K (label true) ((1/2 : ℂ) • ρ) + K (label false) ((1/2 : ℂ) • ρ) := by
  rw [follow,← choices.sum_comp,Fintype.sum_bool]
  have f (a : Bool) : choices a = index a := rfl
  simp only [f,coin_report,coin_branch]

variable {s : ℕ} (A : Program 0 s) (ok : Valid A) (t : Bits s → Report)
local notation "old" => CircuitDefer.action A ok t

theorem old_follows {r : ℕ} (K : After 1 r) (z : ∀ m, K m 0 = 0) (ρ : JointOperator 1 r) :
    follow (old) K ρ = K (t (history A)) ρ := by
  let j : Fin (old).outcomes := basis s (history A)
  rw [follow,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [old_branch A ok t j ρ,ite_eq_left rfl]
    simp only [CircuitDefer.action,j,Equiv.symm_apply_apply]
  · intro i _ ne
    rw [old_branch A ok t i ρ,ite_eq_right ne,z]

theorem different (b : Bool) :
    selected coin (picks b) (1 : JointOperator 1 1) ≠
      selected (old) (picks b) (1 : JointOperator 1 1) := by
  rw [fair,old_selected]
  intro e
  have same := congrArg (fun M : JointOperator 1 1 => M (0,0) (0,0)) e
  split at same <;> norm_num at same

theorem separation : ¬ Equivalent coin (old) :=
  fun h => different A ok t true (h.selected (picks true) 1)

/--
At zero private width, no valid adaptive program without work qubits
realizes the fair-bit action under all permitted continuations.
-/
theorem strict : ¬ ∃ (s : ℕ) (P : Program 0 s) (v : Valid P) (f : Bits s → Report),
    Equivalent (CircuitDefer.action P v f) coin := by
  rintro ⟨_,P,v,f,h⟩
  exact separation P v f h.symm

end
end OwfCommit.FreshAncilla.Coin
