import OwfCommit.Circuits.Ancillas.Family
import OwfCommit.Circuits.Ancillas.Action

/-!
# A verifier without work qubits inside the fresh-register model

Appending zero qubits preserves the program itself. The work measurement
has one outcome. The classical observer receives exactly the original
word, so both original TM0 machines can be used with their original
clocks. Each history is preserved before any sum over histories.
-/
namespace OwfCommit.FreshAncilla

open ClassicalInteraction Matrix ProverInstruments
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open FiniteGateSet (basis)
open CircuitDefer (Program Valid path)
open CircuitContinuation (Report After Equivalent follow)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option maxRecDepth 2600

variable {q s r : ℕ}

def zeroHistory (h : Bits (0+s)) : Bits s := fun i => h (Fin.natAdd 0 i)

theorem zeroHistory_bits (u : Fin (2^0)) (h : Bits s) :
    zeroHistory (bits u h) = h := by
  funext i
  simp only [zeroHistory,bits,Fin.append_right]

theorem bits_zeroHistory (h : Bits (0+s)) : bits (w := 0) 0 (zeroHistory h) = h := by
  funext i
  refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
  exact Fin.append_right _ _ _

theorem zeroHistory_word (h : Bits (0+s)) : List.ofFn (zeroHistory h) = List.ofFn h := by
  conv => rhs; rw [← bits_zeroHistory h,bits,List.ofFn_fin_append]
  rfl

theorem zero_generated {X : Type} {R Q S : X → ℕ} {U : X → Message}
    {P : ∀ x, Program (Q x) (S x)} {D : ∀ x, Bits (S x) → Message}
    (G : CircuitFeedforward.Generated R U P D) :
    Generated (q := Q) (w := fun _ => 0) R U P (fun x h => D x (zeroHistory h)) := by
  refine ⟨G.1,?_⟩
  obtain ⟨Λ,init,T,fin,c,k,run⟩ := G.2
  refine ⟨Λ,init,T,fin,c,k,?_⟩
  rintro ⟨x,h⟩
  have e := run ⟨x,zeroHistory h⟩
  dsimp only at e
  rw [zeroHistory_word] at e
  exact e

def zero (V : AdaptiveVerifier.Family) : Family where
  coefficient := V.coefficient
  degree := V.degree
  work _ := 0
  records := V.records
  program := V.program
  valid := V.valid
  output x h := V.output x (zeroHistory h)
  generated := zero_generated V.generated

theorem zero_output (V : AdaptiveVerifier.Family) (x : V.toSource.Domain)
    (h : Bits (V.records x)) :
    (zero V).output x (bits (w := 0) 0 h) = V.output x h :=
  congrArg (V.output x) (zeroHistory_bits 0 h)

theorem pair_empty (i : Fin (2^q)) (u : Fin (2^0)) : pairBasis q 0 (i,u) = i := by
  rw [pairBasis_apply]
  have e : Fin.append ((basis q).symm i) ((basis 0).symm u) = (basis q).symm i := by
    funext j
    exact Fin.append_left _ _ j
  rw [e]
  exact (basis q).apply_symm_apply _

theorem zero_slice (P : Program q s) (u : Fin (2^0)) (h : Bits s) :
    slice (w := 0) (q := q) P u h = path P h := by
  ext i j : 1
  simp only [slice,Matrix.submatrix_apply,pair_empty]

def zeroOutcome (s : ℕ) : Fin (2^s) ≃ Fin (2^0 * 2^s) where
  toFun i := (results 0 s).symm (0,(basis s).symm i)
  invFun j := basis s (results 0 s j).2
  left_inv i := by simp only [Equiv.apply_symm_apply]
  right_inv j := by
    apply (results 0 s).injective
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    exact Prod.ext (by apply Fin.ext; omega) rfl

section Action

variable (P : Program q s) (ok : Valid P) (t : Bits s → Report)

theorem zero_report (i : Fin (2^s)) :
    (action (q := q) (w := 0) P ok (fun h => t (zeroHistory h))).report (zeroOutcome s i) =
      (CircuitDefer.action P ok t).report i := by
  change (action (q := q) (w := 0) P ok _).report
    ((results 0 s).symm (0,(basis s).symm i)) = _
  rw [report_result,zeroHistory_bits]
  rfl

theorem zero_branch (i : Fin (2^s)) (ρ : JointOperator (2^q) r) :
    (action (q := q) (w := 0) P ok (fun h => t (zeroHistory h))).instrument.branch
      (zeroOutcome s i) ρ = (CircuitDefer.action P ok t).instrument.branch i ρ := by
  change (action (q := q) (w := 0) P ok _).instrument.branch
    ((results 0 s).symm (0,(basis s).symm i)) ρ = _
  rw [branch_result,zero_slice]
  simp only [CircuitDefer.action,Instrument.branch,Finset.univ_unique,Finset.sum_singleton]

/-- The bijection gives equality for all continuations, even those
which do not preserve zero. -/
theorem zero_follow (K : After (2^q) r) (ρ : JointOperator (2^q) r) :
    follow (action (q := q) (w := 0) P ok (fun h => t (zeroHistory h))) K ρ =
      follow (CircuitDefer.action P ok t) K ρ := by
  let T := action (q := q) (w := 0) P ok (fun h => t (zeroHistory h))
  let f := fun i : Fin (2^0 * 2^s) => K (T.report i) (T.instrument.branch i ρ)
  refine ((zeroOutcome s).sum_comp f).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  unfold f T
  rw [zero_report,zero_branch]

theorem zero_action :
    Equivalent (action (q := q) (w := 0) P ok (fun h => t (zeroHistory h)))
      (CircuitDefer.action P ok t) :=
  fun K _ ρ => zero_follow P ok t K ρ

end Action
end
end OwfCommit.FreshAncilla
