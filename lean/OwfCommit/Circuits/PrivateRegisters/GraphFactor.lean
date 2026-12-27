import OwfCommit.Circuits.PrivateRegisters.Graph

/-!
# Private-state independence of the complete observed log

On an attached input the diagonal log block is a real multiple of the
original private and reference operator. A single experiment with a
one-dimensional idle device determines all coefficients. They are
nonnegative and sum to one, without conditioning on a successful call.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction HamiltonianProtocol Matrix
open FrontierCircuit (Device)
open TranscriptBridge (Update real programs observed sector sector_entry sector_attach attach
  attach_trace attach_pos tracks_repeated classical_reassemble forget)
open scoped ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 2500

variable {m d r : ℕ} (E : Device) (P : BitProtocol) (n h : ℕ)
  (G : Graph h) (C : Cycle h) (δ : Update m) (a : Fin m)

private def probe : JointOperator (1*m) 1 :=
  (real (programs Device.programs) (observed Device.programs E 1 δ)
    P n h G C (1*m)).branch () (attach a (1 : JointOperator 1 1))

def weight (j : Fin m) : ℝ :=
  ((sector j j (probe E P n h G C δ a)) (0,0) (0,0)).re

private theorem nonneg_entry (j : Fin m) :
    0 ≤ (sector j j (probe E P n h G C δ a)) (0,0) (0,0) := by
  have p : (probe E P n h G C δ a).PosSemidef :=
    Instrument.branch_pos _ _ (attach_pos a Matrix.PosSemidef.one)
  rw [sector_entry]
  exact p.diag_nonneg

theorem weight_nonneg (j : Fin m) : 0 ≤ weight E P n h G C δ a j :=
  (Complex.nonneg_iff.mp (nonneg_entry E P n h G C δ a j)).1

theorem weight_sum : ∑ j, weight E P n h G C δ a j = 1 := by
  let τ := probe E P n h G C δ a
  have tr : τ.trace = 1 := by
    have hτ := (real (programs Device.programs) (observed Device.programs E 1 δ)
      P n h G C (1*m)).sum_branch_trace (attach a (1 : JointOperator 1 1))
    rw [Fintype.sum_unique,attach_trace] at hτ
    exact hτ.trans (by simp [Matrix.trace,Matrix.diag])
  have sum : ∑ j, (sector j j τ) (0,0) (0,0) = 1 := by
    rw [← tr]
    simp only [sector_entry,Matrix.trace,Matrix.diag,Fintype.sum_prod_type,
      Fintype.sum_unique]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type,Fintype.sum_unique]
    rfl
  exact (Complex.re_sum _ _).symm.trans (congrArg Complex.re sum)

variable (D : Device) (hd : Stops D.denote d) (he : Stops E.denote 1)
include hd he

theorem factor (ρ : JointOperator d r) (j : Fin m) :
    sector j j ((real (programs Device.programs) (observed Device.programs D d δ)
      P n h G C (d*m)).branch () (attach a ρ)) = weight E P n h G C δ a j • ρ := by
  ext u v : 1
  have hρ : SameBlock u v (0,0) (0,0) (attach a ρ)
      (attach a (ρ u v • (1 : JointOperator 1 1))) := by
    intro k l
    rw [sector_attach,sector_attach]
    split <;> simp
  have same := repeated D E P n h G C d 1 hd he δ hρ j j
  rw [same,Matrix.smul_apply,Complex.real_smul]
  have scalar :
      (weight E P n h G C δ a j : ℂ) = (sector j j (probe E P n h G C δ a)) (0,0) (0,0) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (nonneg_entry E P n h G C δ a j)).2
  rw [scalar,mul_comm _ (ρ u v)]
  simp only [probe,sector,Instrument.branch,attach,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.smul_sum,Matrix.smul_apply,smul_eq_mul]

theorem forget_idle (ρ : JointOperator d r) :
    forget ((real (programs Device.programs) (observed Device.programs D d δ)
      P n h G C (d*m)).branch () (attach a ρ)) = ρ := by
  unfold forget
  simp_rw [factor E P n h G C δ a D hd he ρ]
  rw [← Finset.sum_smul,weight_sum,one_smul]

theorem product (valid : IsCycle C) (inside : Contains G C) (ρ : JointOperator d r) :
    (real (programs Device.programs) (observed Device.programs D d δ)
      P n h G C (d*m)).branch () (attach a ρ) =
    ∑ j, attach j (weight E P n h G C δ a j • ρ) := by
  have cl := (tracks_repeated Device.programs D d δ P n h G C valid inside (attach a ρ)).2
  rw [← classical_reassemble cl]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (attach j) (factor E P n h G C δ a D hd he ρ j)

end
end OwfCommit.PrivateDimension
