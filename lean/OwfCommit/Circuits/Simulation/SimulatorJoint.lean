import OwfCommit.Circuits.Simulation.SimulatorTrace

/-!
# Exact simulation on joint operators

The physical simulator traces out all the extra wires. The initialized
columns imply that all three nonzero high-ancilla slices vanish, without
conditioning the simulation on observing the zero slice.
-/
namespace OwfCommit.CircuitSimulatorTrace

open ClassicalInteraction Matrix SequentialVerifier
open PhysicalWorkspace (Program)
open CircuitGates (Circuit)
open scoped Kronecker

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {d r : ℕ}

def embed (ρ : JointOperator d r) : JointOperator (2^wires d) r :=
  let E := pad d ⊗ₖ (1 : Operator r)
  E * ρ * Eᴴ

theorem embed_injective : Function.Injective (embed (d := d) (r := r)) := by
  let E := pad d ⊗ₖ (1 : Operator r)
  have gram : Eᴴ * E = 1 := by
    rw [show E = _ from rfl,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,Matrix.one_mul,pad_gram,Matrix.one_kronecker_one]
  have recover (ρ : JointOperator d r) : Eᴴ * embed ρ * E = ρ := by
    change Eᴴ * (E * ρ * Eᴴ) * E = ρ
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,gram,Matrix.one_mul,Matrix.mul_assoc,gram,Matrix.mul_one]
  exact Function.LeftInverse.injective (g := fun σ => Eᴴ * σ * E) recover

private theorem embedded_action (K : Operator (2^wires d)) (ρ : JointOperator d r) :
    extendReference _ r K * embed ρ * (extendReference _ r K)ᴴ =
      let A := (K * pad d) ⊗ₖ (1 : Operator r)
      A * ρ * Aᴴ := by
  have h : extendReference _ r K * (pad d ⊗ₖ (1 : Operator r)) =
      (K * pad d) ⊗ₖ (1 : Operator r) := by
    change (K ⊗ₖ (1 : Operator r)) * (pad d ⊗ₖ (1 : Operator r)) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [embed,← h,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem padded_action (K : Operator d) (ρ : JointOperator d r) :
    embed (extendReference d r K * ρ * (extendReference d r K)ᴴ) =
      let A := (pad d * K) ⊗ₖ (1 : Operator r)
      A * ρ * Aᴴ := by
  have h : (pad d ⊗ₖ (1 : Operator r)) * extendReference d r K =
      (pad d * K) ⊗ₖ (1 : Operator r) := by
    change (pad d ⊗ₖ (1 : Operator r)) * (K ⊗ₖ (1 : Operator r)) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [embed,← h,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def Realizes (B : Private (2^wires d)) (I : Private d) : Prop :=
  ∀ {r : ℕ} (ρ : JointOperator d r), B.branch () (embed ρ) = embed (I.branch () ρ)

variable (W : Program d) (h : W.Preserves) (C : Circuit W.q)

theorem realizes (correct : C.matrix * (W.E * (W.circuit h).Z) = W.E * (W.circuit h).rewind) :
    Realizes (instrument (p := wires d) (w := W.bits) C) (W.instrument h) := by
  let K (a : Fin 4) (j : Fin (2^W.bits)) :=
    slice (p := wires d) a j * (C.matrix * prepare (wires d) W.bits)
  let L (j : Fin (2^W.bits)) := (W.instrument h).kraus () j
  have key (a : Fin 4) (j : Fin (2^W.bits)) :
      K a j * pad d = if a = 0 then pad d * L j else 0 := by
    unfold K
    rw [Matrix.mul_assoc,Matrix.mul_assoc,prepare_pad W h,correct,
      ← Matrix.mul_assoc,slice_pad]
    split
    · change pad d * (OutputChannel.discard d (2^W.bits)).kraus j * _ =
        pad d * ((OutputChannel.discard d (2^W.bits)).kraus j * W.columns h)
      rw [W.columns_eq h,Matrix.mul_assoc]
    · rw [Matrix.zero_mul]
  intro r ρ
  let z (a : Fin 4) (j : Fin (2^W.bits)) :=
    extendReference _ r (K a j) * embed ρ * (extendReference _ r (K a j))ᴴ
  change (∑ i : Fin (4*2^W.bits), z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
    embed (∑ j : Fin (2^W.bits), extendReference d r (L j) * ρ * (extendReference d r (L j))ᴴ)
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single_of_mem (0 : Fin 4) (Finset.mem_univ _)]
  · have linear {ι : Type} [Fintype ι] (f : ι → JointOperator d r) :
        embed (∑ i, f i) = ∑ i, embed (f i) := by
      simp only [embed,Matrix.mul_sum,Matrix.sum_mul]
    rw [linear]
    apply Finset.sum_congr rfl
    intro j _
    simp only [z,embedded_action,padded_action,key,ite_true]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro j _
    simp [z,embedded_action,key,ha]

theorem Realizes.sequence {ι : Type} {B : ι → Private (2^wires d)} {I : ι → Private d}
    (go : ∀ i, Realizes (B i) (I i)) (order : List ι) :
    Realizes (SequentialVerifier.sequence (order.map B)) (SequentialVerifier.sequence (order.map I)) := by
  induction order with
  | nil =>
    intro r ρ
    simp [SequentialVerifier.sequence]
  | cons i t ih =>
    intro r ρ
    simp only [List.map_cons,SequentialVerifier.sequence,thenDo_branch,go i]
    exact ih _

theorem Realizes.ofFn {s : ℕ} {B : Fin s → Private (2^wires d)} {I : Fin s → Private d}
    (go : ∀ i, Realizes (B i) (I i)) :
    Realizes (SequentialVerifier.sequence (List.ofFn B)) (SequentialVerifier.sequence (List.ofFn I)) := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  exact Realizes.sequence go _

end
end OwfCommit.CircuitSimulatorTrace
