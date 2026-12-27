import OwfCommit.Simulation.BranchWeights.Layout
import OwfCommit.Simulation.BranchWeights.Tree

/-! Occupied output columns of a coherent script with a zero-width
initial draw. All coins are explicit calls, so paths of the script
index these columns directly. -/
namespace OwfCommit.ProverInitializationTrace

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open UniformWordMachine (Machine)
open RoundSchedulePlan (Plan pad bytes)
open SimulationBranchTree (traces length_outcome outcome_injective)
open VerifierInputWalk (Steps)
open MeasuredGateError (kraus)
open AdaptivePath (Tree)
open CoherentSimulationPad (zeros)
open CoherentSimulationShape
open CoherentSimulationReport (answer verdict)
open CoherentSimulationStage (Bounded ComputesPlan state)
open SimulationBranchLayoutCode (forward)
open SimulationBranchLayoutLabel (label)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

open CoherentSimulationLayout (stage conclude)
open SimulatorCoinsInitShape (prepare)

variable (B : Setup) (M : Machine) (P : Plan (2^B.p) B.k)
    (ok : ComputesPlan B M (fun _ => P)) (size : Bounded B (fun _ => P))

private def tail (i : ℕ) : Steps (physical B M) :=
  ((List.finRange B.t).drop i).flatMap (stage B M) ++ conclude B M

private theorem tail_eq {i : ℕ} (h : i < B.t) :
    tail B M i = stage B M ⟨i,h⟩ ++ tail B M (i+1) := by
  unfold tail
  rw [List.drop_eq_getElem_cons (show i < (List.finRange B.t).length by simpa using h)]
  simp only [List.getElem_finRange,List.flatMap_cons,List.append_assoc]
  rfl

def output (x : Bits B.c) (h : List (Bits B.k)) :=
  traceWord B M (P.accept h) x B.t h (answer B (P.accept h))

theorem length_output (x : Bits B.c) {h : List (Bits B.k)} (hh : h.length = B.t) :
    (output B M P x h).length = workspace B M :=
  trace_length B M _ le_rfl _ hh.le _

include ok size in
theorem advance (x : Bits B.c) (n : ℕ) (h : List (Bits B.k)) (len : h.length + n = B.t) :
    run (tail B M h.length) * insert (state B M rfl x h) =
      ∑ p : (traces P n h).Path,
        insert (place B M rfl (output B M P x ((traces P n h).outcome p))) *
          (traces P n h).product p := by
  induction n generalizing h with
  | zero =>
    have endHist : h.length = B.t := len
    have term : tail B M h.length = conclude B M := by
      rw [tail,endHist,List.drop_eq_nil_of_le (by simp)]
      rfl
    rw [term,state,endHist,verdict B M rfl x endHist _ (ok.done x h endHist),traces]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    simp only [Tree.outcome,Tree.product,Matrix.mul_one]
    rfl
  | succ n ih =>
    have lt : h.length < B.t := by omega
    have next (b : Bits B.k) : (h ++ [b]).length + n = B.t := by
      rw [List.length_append,List.length_singleton]
      omega
    have resume (b : Bits B.k) := ih (h ++ [b]) (next b)
    simp only [List.length_append,List.length_singleton] at resume
    rw [tail_eq B M lt,run_append,Matrix.mul_assoc,
      CoherentSimulationStage.one B M rfl (fun _ => P) x h lt ok size,traces]
    cases word : P.word h with
    | none => exact resume (fun _ => false)
    | some V =>
      let b := fun i : Fin (2^V.env) => pad B.k ((basis V.env).symm i)
      let T := fun i => traces P n (h ++ [b i])
      change _ * (∑ i : Fin (2^V.env), insert (state B M rfl x (h ++ [b i])) *
        kraus (2^B.p) (2^V.env) V.columns i) = ∑ _ : (i : Fin (2^V.env)) × (T i).Path, _
      rw [Fintype.sum_sigma,Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.mul_assoc,resume (b i),Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.mul_assoc]
      rfl

theorem start (zero : B.c = 0) :
    run (prepare B M) * insert (place B M rfl (zeroes (workspace B M))) =
      insert (state B M rfl (zeros B.c) []) := by
  rw [SimulatorCoinsInitShape.start_eq B M rfl,
    Finset.sum_eq_single_of_mem (zeros B.c) (Finset.mem_univ _)]
  · rw [show (invSqrtTwo ^ B.c : ℂ) = 1 from by simp [zero],one_smul]
    rfl
  · intro x _ ne
    exact (ne (by funext i; have := i.isLt; omega)).elim

include ok size in
theorem columns (zero : B.c = 0) :
    run (forward B M) * insert (place B M rfl (zeroes (workspace B M))) =
      ∑ p : (traces P B.t []).Path,
        insert (place B M rfl (output B M P (zeros B.c) ((traces P B.t []).outcome p))) *
          (traces P B.t []).product p := by
  have eq : forward B M = prepare B M ++ tail B M 0 := rfl
  rw [eq,run_append,Matrix.mul_assoc,start B M zero]
  exact advance B M P ok size _ _ [] (by simp)

end
end OwfCommit.ProverInitializationTrace
