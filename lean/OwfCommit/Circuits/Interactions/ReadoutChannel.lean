import OwfCommit.Circuits.Interactions.ReadoutBase

/-!
# The joint channel for a generated field measurement

The Kraus sum below ranges over every work-register outcome. The
physical circuit returns the work qubits to zero on every branch.
Consequently it suffices to read the leading output field and forget
the trailing bits. The equality applies to any joint input operator.
-/
namespace OwfCommit.CircuitReadout

open ClassicalInteraction Matrix OutputChannel
open CompiledViews (withReference)
open FrontierCircuit.Control (Static)
open CircuitOracle (Realizes)
open RetainedView (record)
open RewindCircuit (extend)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {d : ℕ → ℕ} {f : FunctionFamily d} {B : Static d} (n : ℕ)

theorem complete (h : Realizes f B) :
    ∑ c, ∑ u, (kraus B n c u)ᴴ * kraus B n c u = 1 := by
  refine Eq.trans (b := ∑ c, ((record (field f n)).kraus c)ᴴ * (record (field f n)).kraus c)
    (Finset.sum_congr rfl (fun c _ => ?_)) (record (field f n)).complete
  rw [Finset.sum_eq_single_of_mem (zero (B.extra n)) (Finset.mem_univ _)]
  · simp only [kraus_eq n h,ite_true]
  · intro u _ ne
    simp [kraus_eq n h,ne]

def branch (B : Static d) {r : ℕ} (ρ : Operator (2^n*r)) (c : Fin (2^d n)) :=
  ∑ u, extend r (kraus B n c u) * ρ * (extend r (kraus B n c u))ᴴ

def read (B : Static d) {r : ℕ} (ρ : Operator (2^n*r)) :=
  ∑ c, branch n B ρ c

theorem branch_eq (h : Realizes f B) {r : ℕ} (ρ : Operator (2^n*r)) (c : Fin (2^d n)) :
    branch n B ρ c =
      (withReference (record (field f n)) r).kraus c * ρ *
        ((withReference (record (field f n)) r).kraus c)ᴴ := by
  rw [branch,Finset.sum_eq_single_of_mem (zero (B.extra n)) (Finset.mem_univ _)]
  · rw [kraus_eq n h,ite_eq_left rfl]
    rfl
  · intro u _ ne
    rw [kraus_eq n h,ite_eq_right ne]
    have z : extend r (0 : RewindCircuit.Rect (2^n) (2^n*2^d n)) = 0 := by
      ext i j : 1
      simp [extend]
    rw [z,Matrix.zero_mul,Matrix.zero_mul]

theorem joint (h : Realizes f B) {r : ℕ} (ρ : Operator (2^n*r)) :
    read n B ρ = (withReference (record (field f n)) r).apply ρ :=
  Finset.sum_congr rfl fun c _ => branch_eq n h ρ c

theorem entry (h : Realizes f B) {r : ℕ} (ρ : Operator (2^n*r))
    (i j : Fin (2^n)) (a b : Fin (2^d n)) (u v : Fin r) :
    read n B ρ (finProdFinEquiv (finProdFinEquiv (i,a),u))
      (finProdFinEquiv (finProdFinEquiv (j,b),v)) =
      if a = field f n i ∧ b = field f n j ∧ a = b then
        ρ (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) else 0 := by
  rw [joint n h,RetainedView.record_entry]

end
end OwfCommit.CircuitReadout
