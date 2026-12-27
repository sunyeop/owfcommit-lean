import OwfCommit.Recording.EstimatorCircuit.Core
import OwfCommit.Recording.TrialWires.Plan
import OwfCommit.Circuits.Wiring.Basic
import OwfCommit.Recording.TrialWires.Copy



/-! The unused fourth value of the two-bit selector remains separated
from the occupied three-dimensional space at each of the two rotations. -/
namespace OwfCommit.EstimatorCircuit

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGateHadamard (entry)
open ProverResponseLaw (insert)
open scoped Classical ComplexOrder

noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def code : Fin 3 ↪ Bits 2 where
  toFun i := ![decide (i = 2), decide (i = 1)]
  inj' := by
    intro x y h
    have a := congrFun h 0
    have b := congrFun h 1
    fin_cases x <;> fin_cases y <;> simp_all

def position : Fin 3 ↪ Fin (2^2) := code.trans (basis 2).toEmbedding

def low (c t : Fin 2) (ne : c ≠ t) :=
  [stepOf (.x c)] ++ OpeningControlledGateHadamard.word c t ne ++ [stepOf (.x c)]

def prepare := low 1 0 (by decide) ++ low 0 1 (by decide)

def flip (c : Fin 2) (x : Bits 2) := Function.update x c (!x c)

theorem flip_twice (c : Fin 2) (x : Bits 2) : flip c (flip c x) = x := by
  funext i
  by_cases h : i = c <;> simp [h,flip]

theorem preserved {d D : ℕ} (a : Fin d ↪ Fin D) (A : Operator D) (B : Operator d)
    (ha : A * Aᴴ = 1) (hb : B * Bᴴ = 1) (h : A.submatrix a a = B) :
    A * ProverResponseLaw.insert a = ProverResponseLaw.insert a * B := by
  have aa : Aᴴ * A = 1 := (mul_eq_one_comm.mp ha)
  have bb : Bᴴ * B = 1 := (mul_eq_one_comm.mp hb)
  have ii : (ProverResponseLaw.insert a)ᴴ * ProverResponseLaw.insert a = 1 := by
    ext i j
    simp [Matrix.mul_apply,ProverResponseLaw.insert,Matrix.one_apply,eq_comm]
  have mid : (ProverResponseLaw.insert a)ᴴ * A * ProverResponseLaw.insert a = B := by
    rw [← TrialWirePlan.restrict,h]
  have aa' : (A * ProverResponseLaw.insert a)ᴴ * (A * ProverResponseLaw.insert a) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, aa,
      Matrix.one_mul, ii]
  have bb' : (ProverResponseLaw.insert a * B)ᴴ * (ProverResponseLaw.insert a * B) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ProverResponseLaw.insert a)ᴴ, ii,
      Matrix.one_mul, bb]
  have ba : (ProverResponseLaw.insert a * B)ᴴ * (A * ProverResponseLaw.insert a) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ProverResponseLaw.insert a)ᴴ,
      mid, bb]
  have ab := congrArg Matrix.conjTranspose ba
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at ab
  apply sub_eq_zero.mp
  rw [← Matrix.conjTranspose_mul_self_eq_zero]
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,aa',ab,ba,bb']
  simp

theorem low_entry (c t : Fin 2) (ne : c ≠ t) (a b : Bits 2) :
    run (low c t ne) (basis 2 a) (basis 2 b) =
      if a c = b c then
        if b c then (1 : Matrix Bool Bool ℂ) (a t) (b t) else hMatrix (a t) (b t)
      else 0 := by
  let X := (Local.denote (.x c)).val
  have row (j : Fin (2^2)) : X (basis 2 a) j = if j = basis 2 (flip c a) then 1 else 0 := by
    obtain ⟨y,rfl⟩ := (basis 2).surjective j
    change (Local.denote (.x c)).val _ _ = _
    rw [x_entry]
    have aux : a = flip c y ↔ y = flip c a :=
      ⟨fun h => by rw [h,flip_twice],fun h => by rw [h,flip_twice]⟩
    simp only [(basis 2).injective.eq_iff,show Function.update y c (!y c) = flip c y by rfl,aux]
  have col (i : Fin (2^2)) : X i (basis 2 b) = if i = basis 2 (flip c b) then 1 else 0 := by
    obtain ⟨y,rfl⟩ := (basis 2).surjective i
    change (Local.denote (.x c)).val _ _ = _
    rw [x_entry]
    simp [flip]
  have aux : (∀ i : Fin 2, i ≠ t → flip c a i = flip c b i) ↔ a c = b c := by
    constructor
    · intro h
      simpa [flip] using h c ne
    · intro h i hi
      have : i = c := by omega
      simp [this,flip,h]
  rw [low,run_append,run_append]
  simp only [run,Matrix.one_mul]
  change (X * (run (OpeningControlledGateHadamard.word c t ne) * X)) (basis 2 a) (basis 2 b) = _
  simp only [Matrix.mul_apply,row,col,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [entry,aux]
  have non (x : Bits 2) : flip c x t = x t := Function.update_of_ne ne.symm _ _
  simp only [Matrix.one_apply, non]
  cases hb : b c <;> simp [flip,hb]

private def pair : Bool × Bool ≃ Bits 2 where
  toFun i := ![i.1,i.2]
  invFun v := (v 0,v 1)
  left_inv i := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private theorem four (f : Fin (2^2) → ℂ) :
    ∑ i, f i = (f (basis 2 ![true,true]) + f (basis 2 ![true,false]))
      + (f (basis 2 ![false,true]) + f (basis 2 ![false,false])) := by
  rw [← Equiv.sum_comp (pair.trans (basis 2)), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet

theorem prepare_entries : (run prepare).submatrix position position = turn := by
  ext i j : 1
  rw [prepare,run_append, Matrix.submatrix_apply, Matrix.mul_apply, four]
  simp only [position, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,low_entry]
  fin_cases i <;> fin_cases j <;> simp [code,turn,hMatrix,Matrix.one_apply,
    OwfCommit.FiniteGateSet.scale_square]

end
end OwfCommit.EstimatorCircuit




/-! Register order is private memory, workspace, two selector bits and
a clean suffix. Two wires of the clean suffix are the leading clean
wires used by the physical device. -/
namespace OwfCommit.EstimatorCircuit
open Matrix SimulatorCost FiniteGateSet
open CoherentSimulationPad (port zeros port_basis port_inj)
open HeavySourceEstimate.Layout (layout)
open CanonicalFlagCoordinates (address basis_address)
open GuessCircuitCompile (Device)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {p m w : ℕ}

def data (j : Fin (3 * 2^w)) (i : Fin m) : Bool :=
  if hi : i.val < w then (basis w).symm (finProdFinEquiv.symm j).2 ⟨i.val,hi⟩
  else if ht : i.val - w < 2 then code (finProdFinEquiv.symm j).1 ⟨i.val-w,ht⟩
  else false

def tail (fit : w+4 ≤ m) : Fin (3*2^w) ↪ Bits m where
  toFun := data
  inj' := by
    intro x y h
    apply finProdFinEquiv.symm.injective
    apply Prod.ext
    · apply code.injective
      funext i
      have eq := congrFun h ⟨w+i.val,by omega⟩
      simpa [data,i.isLt] using eq
    · apply (basis w).symm.injective
      funext i
      have eq := congrFun h ⟨i.val,by omega⟩
      simpa [data,i.isLt] using eq

def place (p : ℕ) (fit : w+4 ≤ m) : Fin (2^p * (3 * 2^w)) ↪ Fin (2^(p+m)) where
  toFun j := port (p := p) rfl (tail fit (finProdFinEquiv.symm j).2) (finProdFinEquiv.symm j).1
  inj' := by
    intro x y h
    obtain ⟨a,b⟩ := port_inj h
    exact finProdFinEquiv.symm.injective (Prod.ext b ((tail fit).injective a))

def tuple (i : Fin (2^p)) (t : Fin 3) (j : Fin (2^w)) :=
  finProdFinEquiv (i,finProdFinEquiv (t,j))

theorem tuples (a : Fin (2^p * (3 * 2^w))) :
    ∃ i t j, a = tuple (p := p) (w := w) i t j := by
  obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,t,j,rfl⟩

theorem tuple_layout (i : Fin (2^p)) (t : Fin 3) (j : Fin (2^w)) :
    layout (2^p) (2^w) (tuple i t j) = (t,finProdFinEquiv (i,j)) := by
  simp [layout,tuple]

def state (i : Fin (2^p)) (t : Fin 3) (j : Fin (2^w)) : Bits (p+m) :=
  Fin.append ((basis p).symm i) (data (finProdFinEquiv (t,j)))

section
variable (fit : w+4 ≤ m)

theorem at_tuple (i : Fin (2^p)) (t : Fin 3) (j : Fin (2^w)) :
    place p fit (tuple i t j) = basis (p+m) (state i t j) := by
  simp only [place,tuple,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,port_basis]
  rfl

theorem data_blank (w m : ℕ) :
    data (finProdFinEquiv ((0 : Fin 3),(0 : Fin (2^w)))) = zeros m := by
  funext i
  have h : code 0 = zeros 2 := by funext t; fin_cases t <;> rfl
  simp only [data,Equiv.symm_apply_apply,CoherentSimulationPad.unzero,h,zeros]
  split <;> simp

variable (D : Device (2^p)) (ok : D.word.bits+4 ≤ m)

theorem blank_tail : tail ok (blank D) = zeros m := by
  change data (finProdFinEquiv ((0:Fin 3),PermutationDecoder.binary D.word.bits
    (zeros D.word.bits))) = zeros m
  rw [← NPFastBinary.binary_eq, CoherentSimulationPad.zero,data_blank]

theorem entry_blank (i : Fin (2^p)) :
    place p ok (finProdFinEquiv (i,blank D)) = port (p := p) rfl (zeros m) i := by
  simp only [place,Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, blank_tail]

end

def suffix (p m : ℕ) : Fin m ↪ Fin (p+m) where
  toFun := Fin.natAdd p
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def selectors (p : ℕ) (fit : w+4 ≤ m) : Fin 2 ↪ Fin (p+m) where
  toFun i := Fin.natAdd p ⟨w+i.val,by omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel (congrArg Fin.val h)))

def active (p : ℕ) (fit : w+4 ≤ m) : Fin (p+w+2) ↪ Fin (p+m) where
  toFun i := ⟨if i.val < 2 then p+m-2+i.val else i.val-2,by split <;> omega⟩
  inj' x y h := by
    have eq := congrArg Fin.val h
    apply Fin.ext
    simp only at eq
    split_ifs at eq <;> omega

variable (fit : w+4 ≤ m)

theorem suffix_eq (i : Fin (2^p)) (j : Fin (3*2^w)) :
    (basis (p+m)).symm (place p fit (finProdFinEquiv (i,j))) ∘ suffix p m = tail fit j := by
  simp only [place,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,port_basis]
  funext x
  exact Fin.append_right _ _ _

variable (i : Fin (2^p)) (t : Fin 3) (j : Fin (2^w))

theorem selectors_eq : state i t j ∘ selectors p fit = code t := by
  funext x
  simp only [Function.comp_apply,state,selectors, Function.Embedding.coeFn_mk,Fin.append_right]
  simp [data,x.isLt]

theorem memory_at (a : Fin p) :
    state (m := m) i t j (Fin.castAdd m a) = (basis p).symm i a := Fin.append_left _ _ _

include fit in
theorem work_at (a : Fin w) :
    state (m := m) i t j (Fin.natAdd p ⟨a.val,by omega⟩) = (basis w).symm j a := by
  rw [state,Fin.append_right]
  simp [data,a.isLt]

theorem spare_at (a : Fin m) (h : w+2 ≤ a.val) : state i t j (Fin.natAdd p a) = false := by
  rw [state,Fin.append_right]
  simp [data,show ¬a.val < w by omega,show ¬a.val-w < 2 by omega]

theorem active_eq :
    state i t j ∘ active p fit =
      (basis (p+w+2)).symm (address (d := 2^p) (p := p) le_rfl (finProdFinEquiv (i,j))) := by
  rw [basis_address]
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · have a : active p fit 0 = Fin.natAdd p ⟨m-2,by omega⟩ := by
      apply Fin.ext
      simp [active]
      omega
    rw [Function.comp_apply,a,spare_at _ _ _ _ (by simp; omega)]
    rfl
  refine Fin.cases ?_ (fun z => ?_) y
  · have a : active p fit (Fin.succ 0) = Fin.natAdd p ⟨m-1,by omega⟩ := by
      apply Fin.ext
      simp [active]
      omega
    rw [Function.comp_apply,a,spare_at _ _ _ _ (by simp; omega)]
    rfl
  rw [Function.comp_apply,Fin.cons_succ, Fin.cons_succ]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) z
  · have eq : active p fit (Fin.castAdd w a).succ.succ = Fin.castAdd m a := by
      apply Fin.ext
      simp [active]
    rw [eq,memory_at,Fin.append_left]
    rfl
  · have eq : active p fit (Fin.natAdd p b).succ.succ = Fin.natAdd p ⟨b.val,by omega⟩ := by
      apply Fin.ext
      simp [active]
    rw [eq,Fin.append_right]
    exact work_at fit i t j b

end
end OwfCommit.EstimatorCircuit
