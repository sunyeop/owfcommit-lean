import OwfCommit.Circuits.Ancillas.Action

/-!
# A fair classical bit from one temporary qubit

Apply a Hadamard gate to a qubit initialized to zero and measure it. The
measured bit is the entire report. No qubits or history slots are retained.
Each report scales the joint input operator by one half.
-/
namespace OwfCommit.FreshAncilla.Coin

open ClassicalInteraction ProverInstruments Matrix
open CircuitDefer (Program Valid Op path blank selected)
open CircuitContinuation (Report)
open FiniteGateSet (basis stepOf hadamard h_entry hMatrix invSqrtTwo)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open scoped Classical
open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2700

def toss : Program (0+1) 0 := [.gates none [stepOf (.h 0)]]

theorem valid : Valid toss := by simp [Valid,toss,Op.destination]

def label (b : Bool) : Report := some ([b],[])
def observe (h : Bits (1+0)) := label (h 0)

def coin : Action Message 1 := action (q := 0) (w := 1) toss valid observe

def address (b : Bool) := basis 1 (fun _ => b)
def index (b : Bool) : Fin coin.outcomes := (results 1 0).symm (address b,blank 0)
def value (i : Fin coin.outcomes) := (basis 1).symm (results 1 0 i).1 0

theorem value_index (b : Bool) : value (index b) = b := by
  simp only [value,index,address,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem index_value (i : Fin coin.outcomes) : index (value i) = i := by
  apply (results 1 0).injective
  rw [index,Equiv.apply_symm_apply]
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  change basis 1 (fun _ => value i) = (results 1 0 i).1
  apply (basis 1).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

def choices : Bool ≃ Fin coin.outcomes := ⟨index,value,value_index,index_value⟩

theorem coin_report (b : Bool) : coin.report (index b) = label b := by
  refine (report_result (q := 0) (w := 1) toss valid observe (address b) (blank 0)).trans ?_
  change label (Fin.append ((basis 1).symm (address b)) (blank 0)
    (Fin.castAdd 0 (0 : Fin 1))) = _
  rw [Fin.append_left,address,Equiv.symm_apply_apply]

theorem toss_path (h : Bits 0) : path toss h = (hadamard (0 : Fin 1)).val := by
  have e : h = blank 0 := Subsingleton.elim _ _
  subst h
  simp [toss,path,CircuitDefer.advance,CircuitDefer.start,Op.kraus,Op.previous,
    CircuitDefer.enabled,SimulatorCost.run,FiniteGateSet.Local.denote]

private theorem pair (i : Fin (2^0)) (u : Fin (2^1)) : pairBasis 0 1 (i,u) = u := by
  apply Fin.ext
  rw [pairBasis_apply,CanonicalFlagCoordinates.basis_append_val,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have z : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  simp [z]

theorem amplitude (u : Fin (2^1)) :
    (hadamard (0 : Fin 1)).val u 0 = invSqrtTwo := by
  obtain ⟨a,rfl⟩ := (basis 1).surjective u
  have z : basis 1 (blank 1) = 0 := CircuitBorn.zero_index 1
  rw [← z,h_entry,ite_eq_left]
  · simp [hMatrix,blank]
  · intro j
    exact (j.property (Subsingleton.elim _ _)).elim

theorem toss_slice (u : Fin (2^1)) (h : Bits 0) :
    slice (q := 0) (w := 1) toss u h = invSqrtTwo • (1 : Operator 1) := by
  ext i j : 1
  rw [slice,Matrix.submatrix_apply,toss_path,pair,pair,amplitude]
  have e : i = j := Subsingleton.elim (α := Fin 1) _ _
  simp [e]

private theorem sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    (invSqrtTwo • (1 : Matrix ι ι ℂ)) * ρ * (invSqrtTwo • (1 : Matrix ι ι ℂ))ᴴ =
      (1/2 : ℂ) • ρ := by
  have h : star invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,h,OwfCommit.FiniteGateSet.scale_square]

theorem coin_branch {r : ℕ} (b : Bool) (ρ : JointOperator 1 r) :
    coin.instrument.branch (index b) ρ = (1/2 : ℂ) • ρ := by
  refine (branch_result (q := 0) (w := 1) toss valid observe (address b) (blank 0) ρ).trans ?_
  have e : extendReference (2^0) r 1 = 1 := Matrix.one_kronecker_one
  dsimp only
  rw [toss_slice,map_smul,e]
  exact sandwich ρ

theorem coin_weight (b : Bool) (ρ : State 1) :
    coin.weight ρ (index b) = 1/2 := by
  have out : coin.branch ρ (index b) = (1/2 : ℂ) • ρ.density := by
    simp only [coin,index,Action.branch,action,Equiv.apply_symm_apply,Finset.univ_unique,
      Finset.sum_singleton,toss_slice]
    exact sandwich ρ.density
  rw [Action.weight,out,Matrix.trace_smul,ρ.normalized]
  norm_num

theorem coin_probability (b : Bool) (ρ : State 1) :
    (coin.outcomeLaw ρ (index b)).toReal = 1/2 := by
  rw [Action.outcomeLaw,PMF.ofFintype_apply,coin_weight,ENNReal.toReal_ofReal (by norm_num)]

def picks (b : Bool) (m : Report) := decide (m = label b)

theorem fair {r : ℕ} (b : Bool) (ρ : JointOperator 1 r) :
    selected coin (picks b) ρ = (1/2 : ℂ) • ρ := by
  rw [selected,← choices.sum_comp,Fintype.sum_bool]
  have f (a : Bool) : choices a = index a := rfl
  cases b <;> simp [f,coin_report,coin_branch,picks,label]

end
end OwfCommit.FreshAncilla.Coin
