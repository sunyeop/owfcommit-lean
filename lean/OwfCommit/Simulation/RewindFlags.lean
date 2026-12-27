import OwfCommit.Binding.FiniteFlagPhase
import OwfCommit.Simulation.RewindSubspaceError

/-! The two exact phases of the physical rewind word on its logical
register. Only the forward stage needs an approximation bound. -/
namespace OwfCommit.RewindFlags

open Matrix SimulatorCost RewindCircuit FiniteGateSet FiniteFlagPhase
open UniformRewind
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open private OwfCommit.RewindCircuit.zeroEmbedding from OwfCommit.Simulation.RewindCircuit

variable {d : ℕ} (C : Circuit d)

/-- The logical workspace-zero test checks only the workspace coordinate. -/
def zeroSelector (j : Fin (d*C.workspace)) : Bool :=
  decide ((finProdFinEquiv.symm j).2 = C.zero)

theorem match_projector : C.M = EdgeDephasing.selectionProjector C.matchFlag := rfl

theorem zero_projector : C.Z * C.Zᴴ = EdgeDephasing.selectionProjector (zeroSelector C) := by
  ext i j : 1
  obtain ⟨⟨a,u⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := C.workspace)).surjective i
  obtain ⟨⟨b,v⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := C.workspace)).surjective j
  rw [Matrix.mul_apply]
  simp only [Circuit.Z,OwfCommit.RewindCircuit.zeroEmbedding,Matrix.conjTranspose_apply,
    (finProdFinEquiv (m := d) (n := C.workspace)).injective.eq_iff,Prod.mk.injEq,apply_ite,star_one,star_zero,
    EdgeDephasing.selectionProjector,Matrix.diagonal_apply,zeroSelector,Equiv.symm_apply_apply]
  by_cases hu : u = C.zero <;> by_cases hv : v = C.zero
  · simp [hu,hv]
  · simp [hu,hv,Ne.symm hv]
  · simp [hu,hv]
  · simp [hu,hv]

section Layout

variable {q : ℕ} (E : Rect (d*C.workspace) (2^q))

/-- The emitted phase words act exactly on the encoded logical register. -/
structure Flags (matchPhase zeroPhase : WireWord q) : Prop where
  match_exact : run matchPhase * E = E * (1 + (Complex.I-1) • C.M)
  zero_exact : run zeroPhase * E = E * (1 + (Complex.I-1) • (C.Z * C.Zᴴ))

namespace Flags

/-- A physical match bit and a workspace zero test suffice to construct
both exact words. The zero-test flag starts clean on the encoded space. -/
theorem ofLayout (matchBit cleanBit spare : Fin q) (controls : List (Fin q))
    (separate : (cleanBit::spare::controls).Nodup)
    (matchCarries : Carries E (fun i => (basis q).symm i matchBit) C.matchFlag)
    (clean : ∀ i j, E i j ≠ 0 → (basis q).symm i cleanBit = false)
    (zeroCarries : Carries E (fun i => controls.all (fun k => !(basis q).symm i k)) (zeroSelector C)) :
    Flags C E (mark matchBit) (zeroWorkspace controls cleanBit spare separate) where
  match_exact := by
    rw [match_projector]
    exact mark_intertwines matchBit E C.matchFlag matchCarries
  zero_exact := by
    rw [zero_projector]
    exact zeroWorkspace_intertwines controls cleanBit spare separate E (zeroSelector C) clean zeroCarries

private theorem insert_support {w : ℕ} (encoding : Fin w ↪ Fin (2^q)) (i : Fin (2^q)) (j : Fin w)
    (active : ProverResponseLaw.insert encoding i j ≠ 0) : i = encoding j := by
  by_contra absent
  exact active (by simp [ProverResponseLaw.insert,absent])

/-- For a basis encoding, verify the layout by checking the physical address of each logical
coordinate. -/
theorem ofBasis (encoding : Fin (d*C.workspace) ↪ Fin (2^q))
    (matchBit cleanBit spare : Fin q) (controls : List (Fin q)) (separate : (cleanBit::spare::controls).Nodup)
    (matchLabels : ∀ j, (basis q).symm (encoding j) matchBit = C.matchFlag j)
    (cleanLabels : ∀ j, (basis q).symm (encoding j) cleanBit = false)
    (zeroLabels : ∀ j, controls.all (fun k => !(basis q).symm (encoding j) k) = zeroSelector C j) :
    Flags C (ProverResponseLaw.insert encoding) (mark matchBit) (zeroWorkspace controls cleanBit spare separate) :=
  ofLayout C (ProverResponseLaw.insert encoding) matchBit cleanBit spare controls separate
    (fun i j active => by simpa only [insert_support encoding i j active] using matchLabels j)
    (fun i j active => by simpa only [insert_support encoding i j active] using cleanLabels j)
    (fun i j active => by simpa only [insert_support encoding i j active] using zeroLabels j)

variable {C E} {M Z : WireWord q} (flags : Flags C E M Z)

include flags in
theorem match_error {G : GateSet} (K : Code G C) :
    RewindSubspaceError.error E M (referenceStage K .matchPhase) = 0 := by
  change ‖run M * E - E * run K.matchPhase‖ = 0
  rw [flags.match_exact,K.match_eq,sub_self,norm_zero]

include flags in
theorem zero_error {G : GateSet} (K : Code G C) :
    RewindSubspaceError.error E Z (referenceStage K .zeroPhase) = 0 := by
  change ‖run Z * E - E * run K.zeroPhase‖ = 0
  rw [flags.zero_exact,K.zero_eq,sub_self,norm_zero]

include flags in
/-- The complete rewind uses the forward approximation three times.
The match and zero stages contribute no error. -/
theorem rewind_error {G : GateSet} (K : Code G C) (emit : Stage → StageOutput gates (2^q))
    (matchWord : (emit .matchPhase).word = M) (zeroWord : (emit .zeroPhase).word = Z) :
    RewindSubspaceError.error E (generate emit).word K.word ≤
      3 * RewindSubspaceError.error E (emit .dilation).word K.dilation := by
  have whole := RewindSubspaceError.rewind K E emit
  change _ ≤ 3 * RewindSubspaceError.error E (emit .dilation).word K.dilation +
    RewindSubspaceError.error E (emit .matchPhase).word (referenceStage K .matchPhase) +
    RewindSubspaceError.error E (emit .zeroPhase).word (referenceStage K .zeroPhase) at whole
  rw [matchWord,zeroWord,flags.match_error K,flags.zero_error K,add_zero,add_zero] at whole
  exact whole

end Flags
end Layout

end
end OwfCommit.RewindFlags
