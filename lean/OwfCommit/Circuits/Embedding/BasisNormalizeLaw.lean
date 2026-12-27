import OwfCommit.Circuits.Embedding.BasisNormalizeWire

/-!
# The joint Born distribution and the fixed output field

The joint distribution is transported along the basis injection before
any wires are discarded. On its image the new output port decodes exactly
the old result, including invalid layouts and unsuccessful flags.
-/
namespace OwfCommit.CircuitBasis.Normalize

open Matrix SimulatorCost FiniteGateSet
open UniformInverter (Readout zeroBasis)
open VerifierInputWalk (Steps)
open CircuitWiring (rename)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (R : Readout) (n q m a : ℕ)

theorem joint (x : Bits m) (w : Steps (q+(m+a))) :
    born (n+1+q) a x (rename (route R n q (m+a)) w) =
      (born q a x w).map (relabel R n q (m+a)) := by
  ext j
  have col := congrFun (congrFun (action R n q (m+a) w) j) (input q a x (zeroBasis q))
  simp only [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,ite_mul,
    mul_one,mul_zero,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,start] at col
  rw [born_apply,col,PMF.map_apply,tsum_fintype]
  by_cases h : ∃ i, j = relabel R n q (m+a) i
  · obtain ⟨i,rfl⟩ := h
    simp [(relabel R n q (m+a)).injective.eq_iff,born_apply]
  · have skip (i) : j ≠ relabel R n q (m+a) i := fun eq => h ⟨i,eq⟩
    simp [skip]

private theorem flag_bit (s : ℕ) (j : Fin (2^(q+s))) (fit : R.Fits n q) :
    (basis _).symm (relabel R n q s j) ⟨0,by omega⟩ =
      (basis _).symm j ⟨R.flag,by have := fit.1; omega⟩ := by
  let i : Fin (q+s) := ⟨R.flag,by have := fit.1; omega⟩
  have h : route R n q s i = ⟨0,by omega⟩ := Fin.ext (flag R n q fit)
  exact h ▸ relabel_bit R n q s j i

private theorem candidate_bit (s : ℕ) (j : Fin (2^(q+s))) (fit : R.Fits n q) (k : Fin n) :
    (basis _).symm (relabel R n q s j) ⟨1+k.val,by omega⟩ =
      (basis _).symm j ⟨R.first+k.val,by have := fit.2.1; omega⟩ := by
  let i : Fin (q+s) := ⟨R.first+k.val,by have := fit.2.1; omega⟩
  have h : route R n q s i = ⟨1+k.val,by omega⟩ := Fin.ext (candidate R n q fit k)
  exact h ▸ relabel_bit R n q s j i

private theorem read_full (s : ℕ) (j : Fin (2^(q+s))) (fit : R.Fits n q) :
    standard.read n (n+1+q+s) (relabel R n q s j) = R.read n (q+s) j := by
  have left : standard.Fits n (n+1+q+s) := by
    unfold Readout.Fits standard
    dsimp only
    omega
  have right : R.Fits n (q+s) := ⟨(fit.1.trans_le (Nat.le_add_right _ _)),
    fit.2.1.trans (Nat.le_add_right _ _),fit.2.2⟩
  simp only [Readout.read,dite_eq_left left,dite_eq_left right]
  simp only [standard]
  rw [flag_bit R n q s j fit,funext (candidate_bit R n q s j fit)]

theorem read (j : Fin (2^(q+(m+a)))) :
    standard.read n (n+1+q) (front (n+1+q) m a (relabel R n q (m+a) j)) =
      R.read n q (front q m a j) := by
  change (standard.read n (n+1+q) ∘ front (n+1+q) m a) _ = (R.read n q ∘ front q m a) j
  rw [← read_front standard n (n+1+q) m a (standard_fits n q)]
  by_cases fit : R.Fits n q
  · rw [← read_front R n q m a fit]
    exact read_full R n q _ j fit
  · have left : standard.Fits n (n+1+q+(m+a)) := by
      unfold Readout.Fits standard
      dsimp only
      omega
    simp only [Function.comp_apply,Readout.read,dite_eq_left left,dite_eq_right fit]
    simp only [standard,relabel_zero R n q (m+a) fit j,Bool.false_eq_true,ite_false]

theorem distribution (x : Bits m) (w : Steps (q+(m+a))) :
    ((born (n+1+q) a x (rename (route R n q (m+a)) w)).map
      (front (n+1+q) m a)).map (standard.read n (n+1+q)) =
      ((born q a x w).map (front q m a)).map (R.read n q) := by
  rw [joint,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  exact congrArg (PMF.map · (born q a x w)) (funext (read R n q m a))

end
end OwfCommit.CircuitBasis.Normalize
