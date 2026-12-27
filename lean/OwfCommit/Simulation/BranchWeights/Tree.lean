import OwfCommit.Simulation.BranchWeights.Spec
import OwfCommit.Circuits.AdaptiveControl.AdaptivePathLayout

/-! Fine measurement histories as paths. A missing call appends an idle
slot, and a measured call appends the padded fine environment index. -/
namespace OwfCommit.SimulationBranchTree

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (Plan eval pad pad_read)
open MeasuredGateError (kraus)
open AdaptivePath (Tree)
open scoped Classical Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {d k : ℕ} (P : Plan d k)

def traces (P : Plan d k) : ℕ → List (Bits k) → Tree (List (Bits k)) d
  | 0, h => .leaf h
  | n+1, h =>
    match P.word h with
    | none => traces P n (h ++ [fun _ : Fin k => false])
    | some V => .step (kraus d (2^V.env) V.columns)
        (fun i => traces P n (h ++ [pad k ((basis V.env).symm i)]))

theorem extends_history (n : ℕ) (h : List (Bits k)) (p : (traces P n h).Path) :
    ∃ tail, (traces P n h).outcome p = h ++ tail ∧ tail.length = n := by
  induction n generalizing h with
  | zero => exact ⟨[], (List.append_nil h).symm, rfl⟩
  | succ n ih =>
    revert p
    rw [traces]
    cases word : P.word h with
    | none =>
      intro p
      obtain ⟨s,hs,len⟩ := ih (h ++ [fun _ : Fin k => false]) p
      exact ⟨(fun _ : Fin k => false) :: s, hs.trans (List.append_assoc ..), by simp [len]⟩
    | some V =>
      rintro ⟨i,p⟩
      obtain ⟨s,hs,len⟩ := ih (h ++ [pad k ((basis V.env).symm i)]) p
      exact ⟨pad k ((basis V.env).symm i) :: s, hs.trans (List.append_assoc ..), by simp [len]⟩

theorem length_outcome (n : ℕ) (h : List (Bits k)) (p : (traces P n h).Path) :
    ((traces P n h).outcome p).length = h.length + n := by
  obtain ⟨s,eq,len⟩ := extends_history P n h p
  rw [eq,List.length_append,len]

private theorem padded_inj {e : ℕ} (fit : e ≤ k) :
    Function.Injective (fun i : Fin (2^e) => pad k ((basis e).symm i)) := by
  intro i j eq
  apply (basis e).symm.injective
  simpa only [pad_read fit] using congrArg (pad e) eq

/-- Distinct fine paths stay distinct even when a controller gives them
the same public reply. -/
theorem outcome_injective {t : ℕ}
    (fit : ∀ h : List (Bits k), h.length < t → ∀ V, P.word h = some V → V.env ≤ k)
    (n : ℕ) (h : List (Bits k)) (len : h.length + n = t) :
    Function.Injective (traces P n h).outcome := by
  induction n generalizing h with
  | zero =>
    intro a b _
    exact Subsingleton.elim (α := Unit) a b
  | succ n ih =>
    have lt : h.length < t := by omega
    have next (b : Bits k) : (h ++ [b]).length + n = t := by
      rw [List.length_append,List.length_singleton]
      omega
    rw [traces]
    cases word : P.word h with
    | none => exact ih _ (next _)
    | some V =>
      let b := fun i : Fin (2^V.env) => pad k ((basis V.env).symm i)
      let T := fun i => traces P n (h ++ [b i])
      change Function.Injective (Tree.step (kraus d (2^V.env) V.columns) T).outcome
      rintro ⟨i,p⟩ ⟨j,q⟩ eq
      change (T i).outcome p = (T j).outcome q at eq
      obtain ⟨s,hs,_⟩ := extends_history P n (h ++ [b i]) p
      obtain ⟨u,hu,_⟩ := extends_history P n (h ++ [b j]) q
      have heads := hs.symm.trans (eq.trans hu)
      simp only [List.append_assoc,List.append_cancel_left_eq,List.singleton_append,List.cons.injEq] at heads
      have same : i = j := padded_inj (fit h lt V word) heads.1
      subst j
      have ends : p = q := ih _ (next (b i)) eq
      subst q
      rfl

def selected (T : Tree (List (Bits k)) d) (p : T.Path) : Operator d :=
  if P.accept (T.outcome p) then T.product p else 0

private theorem selected_step {m : ℕ} (K : Fin m → Operator d)
    (T : Fin m → Tree (List (Bits k)) d) (i : Fin m) (p : (T i).Path) :
    selected P (.step K T) ⟨i,p⟩ = selected P (T i) p * K i := by
  simp only [selected,Tree.outcome,Tree.product,ite_mul,Matrix.zero_mul]

private theorem extend_mul {r : ℕ} (A B : Operator d) :
    extendReference d r (A * B) = extendReference d r A * extendReference d r B := by
  change (A * B) ⊗ₖ (1 : Operator r) = (A ⊗ₖ (1 : Operator r)) * (B ⊗ₖ (1 : Operator r))
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

/-- Products on fine paths implement the same unnormalized branch, for
an arbitrary reference, including paths ending in rejection. -/
theorem eval_paths {r : ℕ} (n : ℕ) (h : List (Bits k)) (ρ : JointOperator d r) :
    eval P n h ρ = ∑ p : (traces P n h).Path,
      let A := extendReference d r (selected P (traces P n h) p)
      A * ρ * Aᴴ := by
  induction n generalizing h ρ with
  | zero =>
    rw [eval,traces]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    have one : extendReference d r (1 : Operator d) = 1 := Matrix.one_kronecker_one
    have zero : extendReference d r (0 : Operator d) = 0 := map_zero _
    cases hit : P.accept h <;>
      simp [selected,Tree.outcome,Tree.product,one,zero,hit]
  | succ n ih =>
    rw [eval,traces]
    cases word : P.word h with
    | none => exact ih _ _
    | some V =>
      let T := fun i : Fin (2^V.env) => traces P n (h ++ [pad k ((basis V.env).symm i)])
      change (∑ _ : Fin (2^V.env), _) = ∑ _ : (i : Fin (2^V.env)) × (T i).Path, _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih]
      apply Finset.sum_congr rfl
      intro p _
      simp only [selected_step,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end
end OwfCommit.SimulationBranchTree
