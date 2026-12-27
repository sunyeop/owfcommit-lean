import OwfCommit.Recording.TrialSubspace.Uniform
import OwfCommit.Extraction.TerminalLift.SourceReset
import OwfCommit.Extraction.SenderMemory.Effects
import OwfCommit.Recording.GuessCircuit.Linear
import OwfCommit.Circuits.MeasuredPrograms.Events

/-! A coordinate measurement followed by a deterministic overwrite
implements the specified reset channel, including its failure outcome. -/
namespace OwfCommit.SourceCircuit

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation TrialSubspace

open HeavyWorkspaceSender (Layout)
open UniformEstimateRepair
open TrialDilation (forward init)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

open TerminalLiftSource (Resets resets_pull)
open SenderMemoryEffects (obs)
open TrialDilation (effect)

variable {p k t d : ℕ} {X : Type} [Fintype X]

def overwrite (z : Fin (2^p)) (fit : p ≤ k) : Run Unit (2^p) k 2 :=
  TrialSubspace.seq (measureAll fit) (fun i => writeRun i z fit)

theorem overwrite_eval (z : Fin (2^p)) (fit : p ≤ k) (M : Operator (2^p)) :
    eval (overwrite z fit).plan 2 [] (fun _ => M) = M z z • (1 : Operator (2^p)) := by
  unfold overwrite
  change eval _ (1+1) [] _ = _
  rw [eval_seq]
  ext i j : 1
  rw [measure_entry]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,write_entry]
    simp
  · simp [h]

def erased (P : Run X (2^p) k t) (z : Fin (2^p)) (fit : p ≤ k) :
    Run X (2^p) k (t+2) :=
  TrialSubspace.seq P (fun x => changeLabel (overwrite z fit) (fun _ => x))

omit [Fintype X] in
theorem eval_cscale (P : Plan X d k) (t : ℕ) (h : List (Bits k)) (z : ℂ)
    (F : X → Operator d) :
    eval P t h (fun x => z • F x) = z • eval P t h F := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [eval]
    cases P.word h <;>
      simp only [ih,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem all_atoms (P : Plan X d k) (t : ℕ) (J : Instrument X d) (z : X)
    (h : ∀ test : X → Bool, test z = false → eval P t [] (obs test) = ipull J (obs test)) :
    ∀ x, eval P t [] (obs (fun y => decide (y = x))) = effect J x := by
  have atoms (x : X) (ne : x ≠ z) :
      eval P t [] (obs (fun y => decide (y = x))) = effect J x := by
    rw [h _ (by simp [Ne.symm ne]),ipull,Finset.sum_eq_single x]
    · simp only [obs,decide_eq_true_eq,ite_true,Matrix.mul_one,effect]
    · intro y _ neq
      simp [obs,neq]
    · simp
  intro x
  by_cases ne : x = z
  · subst x
    have total : (∑ a, eval P t [] (obs (fun y => decide (y = a)))) = 1 := by
      rw [← MeasuredProgramEvents.eval_sum P t [] (fun a => obs fun y => decide (y = a))]
      simpa [obs] using GuessCircuitLinear.one P t []
    have full : (∑ a, effect J a) = 1 := J.complete
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at total full
    have rest : (∑ a ∈ Finset.univ.erase z, eval P t [] (obs (fun y => decide (y = a)))) =
        ∑ a ∈ Finset.univ.erase z, effect J a :=
      Finset.sum_congr rfl fun a ha => atoms a (Finset.mem_erase.mp ha).1
    rw [rest] at total
    exact add_right_cancel (total.trans full.symm)
  · exact atoms x ne

theorem erased_exact (P : Run X (2^p) k t) (z : Fin (2^p)) (fit : p ≤ k)
    (J : Instrument X (2^p)) (reset : Resets J z) (failure : X)
    (h : ∀ test : X → Bool, test failure = false →
      eval P.plan t [] (obs test) = ipull J (obs test)) :
    Exact (Function.Embedding.refl _) (erased P z fit).plan (t+2) J := by
  intro A
  have decomp (x : X) : A x z z • (1 : Operator (2^p)) =
      ∑ y, A y z z • (obs (fun a => decide (a = y)) x : Operator (2^p)) := by
    simp [obs,smul_ite]
  unfold erased
  rw [eval_seq]
  change eval P.plan t [] (fun x => eval (changeLabel (overwrite z fit) (fun _ => x)).plan 2 [] A) =
    ipull J A
  simp only [eval_changeLabel,Function.comp_def,overwrite_eval]
  simp_rw [decomp]
  rw [MeasuredProgramEvents.eval_sum P.plan t []
      (fun y x => A y z z • obs (fun a => decide (a = y)) x),resets_pull reset]
  apply Finset.sum_congr rfl
  intro y _
  rw [eval_cscale P.plan t [] (A y z z) (obs (fun a => decide (a = y))),
    all_atoms P.plan t J failure h]

end
end OwfCommit.SourceCircuit
