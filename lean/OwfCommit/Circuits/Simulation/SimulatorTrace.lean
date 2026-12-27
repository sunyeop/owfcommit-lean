import OwfCommit.Circuits.GateLists.Gates
import OwfCommit.Simulation.PhysicalWorkspace

/-!
# Physical preparation and discarding for a padded qubit register

The gate array acts on two leading ancillary wires, the full private
qubit register, and a trailing work register. Both outside registers
start at zero. All high and low outcomes are traced out, including the
three nonzero high outcomes. In particular the output does not use a
postselection on the occupied subspace.
-/
namespace OwfCommit.CircuitSimulatorTrace

open ClassicalInteraction Matrix RewindCircuit
open PhysicalWorkspace (Program)
open QubitSubspace (inclusion)
open scoped Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

/-- The order is high ancillas, private wires, trailing workspace. -/
def coord (p w : ℕ) : Fin 4 × Fin (2^p) × Fin (2^w) ≃ Fin (2^(p+w+2)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by rw [pow_add, pow_add]; ring)))

theorem coord_zero {d p w : ℕ} (fit : d ≤ 2^p) (i : Fin d) (j : Fin (2^w)) :
    coord p w (0,Fin.castLEEmb fit i,j) =
      Fin.castLEEmb (CanonicalFlagCoordinates.capacity fit w) (finProdFinEquiv (i,j)) := by
  apply Fin.ext
  change j.val + 2^w*i.val + (2^p*2^w)*0 = j.val + 2^w*i.val
  simp

def initial (p w : ℕ) : Fin (2^p) ↪ Fin (2^(p+w+2)) where
  toFun i := coord p w (0,i,PermutationDecoder.binary w (fun _ => false))
  inj' _ _ same := congrArg (fun a => a.2.1) ((coord p w).injective same)

def prepare (p w : ℕ) : Rect (2^p) (2^(p+w+2)) := ProverResponseLaw.insert (initial p w)

theorem prepare_gram (p w : ℕ) : (prepare p w)ᴴ * prepare p w = 1 :=
  OwfCommit.ProverResponseLaw.insert_isometry _

def slice {p w : ℕ} (a : Fin 4) (j : Fin (2^w)) : Rect (2^(p+w+2)) (2^p) :=
  fun i k => if k = coord p w (a,i,j) then 1 else 0

theorem slice_gram (p w : ℕ) :
    (∑ a : Fin 4, ∑ j : Fin (2^w), (slice (p := p) a j)ᴴ * slice (p := p) a j) = 1 := by
  ext x y : 1
  obtain ⟨⟨a,i,j⟩,rfl⟩ := (coord p w).surjective x
  obtain ⟨⟨b,k,l⟩,rfl⟩ := (coord p w).surjective y
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,slice,
    Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  simp only [apply_ite star,star_one,star_zero,ite_mul,one_mul,zero_mul,← ite_and]
  by_cases h : a = b ∧ i = k ∧ j = l
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [and_self,ite_and]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    split_ifs <;> first | rfl | grind

def discard (p w : ℕ) : OutputChannel.Channel (2^(p+w+2)) (2^p) where
  rank := 4*2^w
  kraus a := slice (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  complete := by
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    exact slice_gram p w

def instrument {p w : ℕ} (C : CircuitGates.Circuit (p+w+2)) : Instrument Unit (2^p) where
  rank _ := (discard p w).rank
  kraus _ j := (discard p w).kraus j * (C.matrix * prepare p w)
  complete := by
    rw [Fintype.sum_unique]
    let U := C.matrix * prepare p w
    have isometry : Uᴴ * U = 1 := by
      rw [show U = C.matrix * prepare p w from rfl,Matrix.conjTranspose_mul,
        Matrix.mul_assoc,← Matrix.mul_assoc C.matrixᴴ,C.gram,Matrix.one_mul,prepare_gram]
    change (∑ j, ((discard p w).kraus j * U)ᴴ * ((discard p w).kraus j * U)) = 1
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc ((discard p w).kraus _)ᴴ,← Matrix.sum_mul]
    rw [(discard p w).complete,Matrix.one_mul,isometry]

variable {d : ℕ}

abbrev wires (d : ℕ) := Nat.clog 2 d

def pad (d : ℕ) : Rect d (2^wires d) := inclusion (Nat.le_pow_clog Nat.one_lt_two d)

@[simp] theorem pad_gram (d : ℕ) : (pad d)ᴴ * pad d = 1 := QubitSubspace.gram _

variable (W : Program d)

theorem prepare_pad (h : W.Preserves) :
    prepare (wires d) W.bits * pad d = W.E * (W.circuit h).Z := by
  ext i j : 1
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  let z := PermutationDecoder.binary W.bits (fun _ => false)
  change (∑ k, prepare (wires d) W.bits i k * (if k = Fin.castLEEmb fit j then 1 else 0)) =
    ∑ k, W.E i k * (if k = finProdFinEquiv (j,z) then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (if i = coord (wires d) W.bits (0,Fin.castLEEmb fit j,z) then (1 : ℂ) else 0) =
    (if i = Fin.castLEEmb W.capacity (finProdFinEquiv (j,z)) then 1 else 0)
  rw [coord_zero]

theorem slice_pad (a : Fin 4) (j : Fin (2^W.bits)) :
    slice (p := wires d) a j * W.E =
      if a = 0 then pad d * (OutputChannel.discard d (2^W.bits)).kraus j else 0 := by
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  ext i k : 1
  obtain ⟨⟨y,z⟩,rfl⟩ := finProdFinEquiv.surjective k
  have entry :
      (slice (p := wires d) a j * W.E) i (finProdFinEquiv (y,z)) =
      if (0 : Fin 4) = a ∧ Fin.castLEEmb fit y = i ∧ z = j then 1 else 0 := by
    change (∑ t, slice (p := wires d) a j i t *
      (if t = Fin.castLEEmb W.capacity (finProdFinEquiv (y,z)) then 1 else 0)) = _
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold slice
    rw [← coord_zero fit y z]
    simp only [wires,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  rw [entry]
  split_ifs with h₁ h₂
  · change _ = ∑ t, (if i = Fin.castLEEmb fit t then 1 else 0) *
      (if finProdFinEquiv (y,z) = finProdFinEquiv (t,j) then 1 else 0)
    simp [h₁.2.2]
    exact h₁.2.1.symm
  · exact False.elim (h₂ h₁.1.symm)
  · change _ = ∑ t, (if i = Fin.castLEEmb fit t then 1 else 0) *
      (if finProdFinEquiv (y,z) = finProdFinEquiv (t,j) then 1 else 0)
    subst a
    by_cases e : z = j
    · simp [e] at h₁
      simp [e,Ne.symm h₁]
    · simp [e]
  · rfl

end
end OwfCommit.CircuitSimulatorTrace
