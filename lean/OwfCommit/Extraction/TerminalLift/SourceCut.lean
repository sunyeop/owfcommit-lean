import OwfCommit.Recording.TrialSubspace.Align
import OwfCommit.Recording.RootCircuit.Read
import OwfCommit.Recording.RepairOperations.Pull

/-! Recover the original sender action of an instrument on a larger register.
Each discarded workspace index is retained as a Kraus index. -/
namespace OwfCommit.TerminalLiftSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open HeavyWorkspaceSender TrialSubspace.Bank PublicHashKey RepairOperation
open MeasuredProgramPlan RootCircuitDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open SourceRootReadout

variable {X : Type} [Fintype X] {d w : ℕ} (L : Layout d w)
  (z : Fin w) (K : Instrument X L.dim)

def block (u v : Fin w) (M : Operator L.dim) : Operator d :=
  M.submatrix (fun i => L.coordinates.symm (i,u)) (fun i => L.coordinates.symm (i,v))

theorem block_up (B : Operator d) : block L z z (up L B) = B := by
  ext i j : 1
  exact (L.extend_entry L B i j z z).trans (ite_eq_left rfl)

theorem block_sum {Y : Type} [Fintype Y] (M : Y → Operator L.dim) :
    block L z z (∑ y, M y) = ∑ y, block L z z (M y) := by
  ext i j : 1
  simp only [block,Matrix.submatrix_apply,Matrix.sum_apply]

theorem block_pull (M : Operator L.dim) (B : Operator d) :
    (∑ y, (block L y z M)ᴴ * B * block L y z M) = block L z z (Mᴴ * up L B * M) := by
  ext i j : 1
  rw [Matrix.sum_apply]
  conv_rhs => rw [block,Matrix.submatrix_apply,Matrix.mul_apply,← L.coordinates.symm.sum_comp,Fintype.sum_prod_type]
  conv_lhs => enter [2,y]; rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro y _
  have col :
      (Mᴴ * up L B) (L.coordinates.symm (i,z)) (L.coordinates.symm (a,y)) =
      ((block L y z M)ᴴ * B) i a := by
    rw [Matrix.mul_apply,← L.coordinates.symm.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ t, (Mᴴ) _ (L.coordinates.symm (b,t)) * L.extend L B (L.coordinates.symm (b,t))
      (L.coordinates.symm (a,y))) = _
    simp only [Layout.extend_entry,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  rw [col]
  rfl

def lowerK (x : X) (a : Fin (K.rank x * w)) : Operator d :=
  let j := (finProdFinEquiv : Fin (K.rank x) × Fin w ≃ _).symm a
  block L j.2 z (K.kraus x j.1)

theorem lower_pull (B : X → Operator d) :
    (∑ x, ∑ a, (lowerK L z K x a)ᴴ * B x * lowerK L z K x a) =
    block L z z (ipull K (fun x => up L (B x))) := by
  unfold ipull
  rw [block_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (finProdFinEquiv : Fin (K.rank x) × Fin w ≃ _).sum_comp]
  simp only [lowerK,Equiv.symm_apply_apply,Fintype.sum_prod_type,block_pull,block_sum]

def lower : Instrument X d where
  rank x := K.rank x * w
  kraus := lowerK L z K
  complete := by
    have eq := lower_pull L z K (fun _ => 1)
    simp only [up_one,ipull,Matrix.mul_one,K.complete] at eq
    exact eq.trans ((congrArg (block L z z) (up_one L).symm).trans (block_up L z 1))

theorem pull_lower (B : X → Operator d) :
    ipull (lower L z K) B = block L z z (ipull K (fun x => up L (B x))) :=
  lower_pull L z K B

theorem factors_lower
    (h : ∀ B : X → Operator d, ∃ M, ipull K (fun x => up L (B x)) = up L M) :
    Factors L (lower L z K) K := by
  intro B
  obtain ⟨M,e⟩ := h B
  rw [pull_lower,e,block_up]

theorem block_test (M : Operator L.dim)
    (h : ∀ ρ σ, L.reduce ρ = L.reduce σ → (M * ρ).trace = (M * σ).trace) :
    M = up L (block L z z M) := by
  ext a b : 1
  obtain ⟨⟨i,s⟩,rfl⟩ := L.coordinates.symm.surjective a
  obtain ⟨⟨j,t⟩,rfl⟩ := L.coordinates.symm.surjective b
  rw [show up L (block L z z M) = L.extend L _ from rfl, Layout.extend_entry]
  let U (x y : Fin w) : Operator L.dim := Matrix.single (L.coordinates.symm (j,y)) (L.coordinates.symm (i,x)) 1
  have e (x y : Fin w) (p q : Fin d) : L.reduce (U x y) p q =
      if p = j ∧ q = i ∧ x = y then 1 else 0 := by
    change (∑ k, U x y (L.coordinates.symm (p,k)) (L.coordinates.symm (q,k))) = _
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · by_cases a : p = j <;> by_cases b : q = i <;> by_cases c : x = y <;>
        simp [U,Matrix.single_apply,a,b,c] <;> grind
    · intro k _ ne
      simp [U,Ne.symm ne]
  by_cases eq : s = t
  · rw [ite_eq_left eq]
    have same : L.reduce (U s t) = L.reduce (U z z) := by ext p q : 1; simp only [e,eq]
    simpa [U,Matrix.trace_mul_single,block] using h _ _ same
  · rw [ite_eq_right eq]
    have zero : L.reduce (U s t) = L.reduce 0 := by
      ext p q : 1
      rw [e]
      simp [Layout.reduce,eq]
    simpa [U,Matrix.trace_mul_single] using h _ _ zero

theorem lower_of_reduce
    (h : ∀ x ρ σ, L.reduce ρ = L.reduce σ →
      L.reduce (branchOperator K x ρ) = L.reduce (branchOperator K x σ)) :
    Factors L (lower L z K) K := by
  apply factors_lower
  intro B
  refine ⟨_,block_test L z _ ?_⟩
  intro ρ σ e
  rw [trace_pull,trace_pull]
  apply Finset.sum_congr rfl
  intro x _
  change (L.extend L (B x) * _).trace = (L.extend L (B x) * _).trace
  rw [trace_extend,trace_extend,h x ρ σ e]

theorem stop {m : ℕ} {A E : Type} [Fintype A] [Fintype E] (J : Instrument (Option A) m)
    (slots ref : ℕ) [NeZero slots] (estimate : Unit → Instrument E m) (value : E → ℝ)
    (tol : ℝ) (fuel : ℕ) (reference : Fin ref) {W : ℕ} [NeZero W] (fit : W ≤ slots) :
    let B := retainedLayout J slots ref
    let T := (RootCircuitBank.fresh J slots ref estimate value tol fuel reference).liveStopped W
    Factors B (lower B (retainedBlank J slots ref reference) T) T := by
  apply lower_of_reduce
  rintro ⟨⟨⟩,j,h,y⟩ ρ σ e
  rw [RootCircuitBank.stopped_reduce J slots ref estimate value tol fuel reference fit j h y ρ,
      RootCircuitBank.stopped_reduce J slots ref estimate value tol fuel reference fit j h y σ,e]

end
end OwfCommit.TerminalLiftSource
