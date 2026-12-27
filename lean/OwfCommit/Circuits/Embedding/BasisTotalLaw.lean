import OwfCommit.Circuits.Embedding.BasisTotalWire

/-!
# Total readout by an ordinary flag-and-candidate circuit

On every register of width at least n + 1, ignore wire 0 and always
return the next n bits. When the field is too short, both laws assign
probability one to failure. No input distribution is fixed here.
-/
namespace OwfCommit.CircuitBasis

open Matrix SimulatorCost FiniteGateSet
open UniformInverter (Readout zeroBasis)
open VerifierInputWalk (Steps)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def totalRead (n q : ℕ) (j : Fin (2^q)) : Option (Bits n) :=
  if h : n+1 ≤ q then
    some (fun i : Fin n => (basis q).symm j ⟨1+i.val,by omega⟩)
  else none

theorem totalRead_some {n q : ℕ} (fit : n+1 ≤ q) (j : Fin (2^q)) :
    totalRead n q j = some (fun i : Fin n => (basis q).symm j ⟨1+i.val,by omega⟩) :=
  dite_eq_left fit

namespace Total

def layout : Readout := ⟨0,2⟩

variable (n q m a : ℕ)

theorem joint (x : Bits m) (w : Steps (q+(m+a))) :
    born (1+q) a x (word q (m+a) w) = (born q a x w).map (relabel q (m+a) true) := by
  ext j
  have col := congrFun (congrFun (action q (m+a) w) j) (input q a x (zeroBasis q))
  simp only [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,ite_mul,
    mul_one,mul_zero,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,start] at col
  rw [born_apply,col,PMF.map_apply,tsum_fintype]
  by_cases h : ∃ i, j = relabel q (m+a) true i
  · obtain ⟨i,rfl⟩ := h
    simp [(relabel q (m+a) true).injective.eq_iff,born_apply]
  · have skip (i) : j ≠ relabel q (m+a) true i := fun eq => h ⟨i,eq⟩
    simp [skip]

private theorem front_bit (j : Fin (2^(q+(m+a)))) (k : Fin q) :
    (basis q).symm (front q m a j) k =
      (basis _).symm j (Fin.castAdd (m+a) k) := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis q (m+a)).surjective j
  rw [front,Equiv.symm_apply_apply,pairBasis_apply,Equiv.symm_apply_apply,Fin.append_left]

private theorem flag_bit (j : Fin (2^(q+(m+a)))) :
    (basis _).symm (front (1+q) m a (relabel q (m+a) true j)) ⟨0,by omega⟩ = true := by
  rw [front_bit]
  exact relabel_head q (m+a) true j

private theorem candidate_bit (fit : n+1 ≤ q) (j : Fin (2^(q+(m+a)))) (i : Fin n) :
    (basis _).symm (front (1+q) m a (relabel q (m+a) true j)) ⟨2+i.val,by omega⟩ =
      (basis _).symm (front q m a j) ⟨1+i.val,by omega⟩ := by
  rw [front_bit,front_bit]
  have eq : Fin.castAdd (m+a) (⟨2+i.val,by omega⟩ : Fin (1+q)) =
      shift q (m+a) (Fin.castAdd (m+a) (⟨1+i.val,by omega⟩ : Fin q)) := by
    apply Fin.ext
    change 2+i.val = 1+(1+i.val)
    omega
  rw [eq,relabel_bit]

theorem fits : layout.Fits n (1+q) ↔ n+1 ≤ q := by
  unfold Readout.Fits layout
  dsimp only
  omega

theorem read (j : Fin (2^(q+(m+a)))) :
    layout.read n (1+q) (front (1+q) m a (relabel q (m+a) true j)) =
      totalRead n q (front q m a j) := by
  by_cases fit : n+1 ≤ q
  · rw [Readout.read,dite_eq_left ((fits n q).mpr fit),totalRead_some fit]
    simp only [layout,flag_bit,ite_true]
    exact congrArg some (funext (candidate_bit n q m a fit j))
  · rw [Readout.read,dite_eq_right (mt (fits n q).mp fit),totalRead,dite_eq_right fit]

theorem distribution (x : Bits m) (w : Steps (q+(m+a))) :
    ((born (1+q) a x (word q (m+a) w)).map (front (1+q) m a)).map (layout.read n (1+q)) =
      ((born q a x w).map (front q m a)).map (totalRead n q) := by
  rw [joint,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  exact congrArg (PMF.map · (born q a x w)) (funext (read n q m a))

end Total
end
end OwfCommit.CircuitBasis
