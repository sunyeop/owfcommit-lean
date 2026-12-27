import OwfCommit.Circuits.Transcript.ReplayState

/-!
# Probability of a malformed simulated record

A single diagonal test recognizes the union of all failures, without a
union bound over the words or the rounds. Its probability on a simulated
output is bounded by the original trace distance whenever the real
output decodes on every occupied sector. The test is used only in the
statistical argument. It need not be implemented by the simulator.
-/
namespace OwfCommit.TranscriptCircuit.SlotBank
open ClassicalInteraction Matrix OutputChannel SequentialSoundness
open TranscriptBridge (sector sector_entry)
open TranscriptBuffer (Processor)
open scoped Classical ComplexOrder ENNReal
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false

variable {n M B d r : ℕ} (s : SlotBank (Fin (logSquaredRounds n)) M B) (H : Processor)

def failure (σ : JointOperator (d*M) r) : ℝ :=
  ∑ c : Fin M, if s.Readout H c then 0 else (sector c c σ).trace.re

theorem failure_zero (σ : JointOperator (d*M) r)
    (ok : ∀ c, sector c c σ ≠ 0 → s.Readout H c) : s.failure H σ = 0 := by
  refine Finset.sum_eq_zero (fun c _ => ?_)
  by_cases z : sector c c σ = 0
  · simp [z]
  · rw [ite_eq_left (ok c z)]

private def alarm (d r : ℕ) : Operator ((d*M)*r) :=
  diagonal fun j =>
    let p : Fin (d*M) × Fin r := finProdFinEquiv.symm j
    let q : Fin d × Fin M := finProdFinEquiv.symm p.1
    if s.Readout H q.2 then 0 else 1

private theorem alarm_pos (d r : ℕ) : (s.alarm H d r).PosSemidef := by
  apply PosSemidef.diagonal
  intro j
  dsimp only
  split <;> simp

private theorem alarm_le (d r : ℕ) : (1 - s.alarm H d r).PosSemidef := by
  rw [alarm,← diagonal_one,diagonal_sub]
  apply PosSemidef.diagonal
  intro j
  dsimp only
  split <;> simp

private theorem alarm_trace (σ : JointOperator (d*M) r) :
    (s.alarm H d r * jointToOperator σ).trace.re = s.failure H σ := by
  let f (j : Fin ((d*M)*r)) := (s.alarm H d r * jointToOperator σ) j j
  change (∑ j, f j).re = _
  rw [← finProdFinEquiv.sum_comp f,Fintype.sum_prod_type,← finProdFinEquiv.sum_comp
      (fun x : Fin (d*M) => ∑ u : Fin r, f (finProdFinEquiv (x,u))),
      Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Complex.re_sum,failure]
  apply Finset.sum_congr rfl
  intro c _
  simp only [f,alarm,diagonal_mul,Equiv.symm_apply_apply,jointToOperator,submatrix_apply]
  by_cases ok : s.Readout H c
  · simp [ok]
  · rw [ite_eq_right ok]
    simp only [ite_eq_right ok,one_mul]
    change _ = (∑ j : Fin d × Fin r, sector c c σ j j).re
    rw [Fintype.sum_prod_type]
    simp only [Complex.re_sum,sector_entry]

/-- The bound permits coherent simulated inputs and arbitrary common
postprocessing before testing the register. It has no multiplicative
loss depending on the dimension or the number of slots. -/
theorem failure_le (v : ReceiverViews) (C : Channel v.dim ((d*M)*r))
    (σ τ : JointOperator (d*M) r)
    (real : C.apply (v.state false) = jointToOperator σ)
    (simulated : C.apply (v.state true) = jointToOperator τ)
    (ok : ∀ c, sector c c σ ≠ 0 → s.Readout H c) :
    ENNReal.ofReal (s.failure H τ) ≤ v.traceDistance := by
  let t := Channel.mapViews v C
  have bound := (t.effectGap_abs_le_traceDistance (s.alarm H d r)
    (s.alarm_pos H d r) (s.alarm_le H d r)).trans (Channel.traceDistance_mapViews_le v C)
  rw [t.effectGap_eq_acceptanceDifference] at bound
  change ENNReal.ofReal |(s.alarm H d r * C.apply (v.state false)).trace.re -
    (s.alarm H d r * C.apply (v.state true)).trace.re| ≤ _ at bound
  rw [real,simulated,s.alarm_trace,s.alarm_trace,s.failure_zero H σ ok,zero_sub,abs_neg] at bound
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans bound

end
end OwfCommit.TranscriptCircuit.SlotBank
