import OwfCommit.Circuits.Frontier.Word

/-!
# The T gate and adjoints in Frontier's general circuit type

This is a local extension of the gate alphabet. The upstream GateCode
itself contains no T instruction. The general PlacedGate and Circuit
operations allow an arbitrary unitary on a fixed number of wires.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (Gate PlacedGate place)
open FiniteGateSet (Local basis tFactor t_entry)
open SZKPhaseAngles (angle angle_unit)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

def phaseBit (x : Bits 1) : ℂ := if x 0 then angle 1 else 1

def phase : Gate 1 := ⟨diagonal phaseBit,by
  apply mem_unitaryGroup_iff.mpr
  change diagonal phaseBit * (diagonal phaseBit)ᴴ = 1
  ext i j : 1
  rw [Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  by_cases e : j = i
  · subst j
    rw [diagonal_apply_eq,Matrix.one_apply_eq]
    unfold phaseBit
    split
    · exact angle_unit 1
    · simp
  · simp [e,Ne.symm e]⟩

variable {q : ℕ}

def oneWire (i : Fin q) : Fin 1 ↪ Fin q :=
  ⟨![i],fun a b _ => Subsingleton.elim a b⟩

def phaseAt (i : Fin q) : PlacedGate q := ⟨1,phase,oneWire i⟩

theorem phase_entry (i : Fin q) (y x : Bits q) :
    (phaseAt i).matrix.val y x = (Local.denote (.t i)).val (basis q y) (basis q x) := by
  classical
  change _ = (FiniteGateSet.phaseT i).val _ _
  rw [PlacedGate.matrix_apply,t_entry]
  have touch : ∀ j, (¬∃ k, oneWire i k = j) ↔ j ≠ i := by
    intro j
    constructor
    · rintro h rfl
      exact h ⟨0,rfl⟩
    · rintro h ⟨k,rfl⟩
      exact h (by rw [Subsingleton.elim k 0]; rfl)
  have local_eq : y ∘ oneWire i = x ∘ oneWire i ↔ y i = x i := by
    refine ⟨fun e => congrFun e 0,fun e => ?_⟩
    funext k
    rw [Subsingleton.elim k 0]
    exact e
  simp only [phaseAt,phase,diagonal_apply,touch,local_eq]
  by_cases eq : y = x
  · subst y
    simp [show phaseBit (x ∘ oneWire i) = tFactor i x from rfl]
  · by_cases rest : ∀ j, j ≠ i → y j = x j
    · have ne : y i ≠ x i := fun e => eq (funext fun j => by
        by_cases h : j = i
        · exact h ▸ e
        · exact rest j h)
      simp [eq,ne]
    · simp [rest,eq]

def adjoint (p : PlacedGate q) : PlacedGate q := ⟨p.arity,p.gate⁻¹,p.wires⟩

theorem adjoint_matrix (p : PlacedGate q) :
    (adjoint p).matrix.val = p.matrix.valᴴ := by
  change ((place p.wires) p.gate⁻¹).val = _
  rw [map_inv]
  rfl

end
end OwfCommit.FrontierCircuit
