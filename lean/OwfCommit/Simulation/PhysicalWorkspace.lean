import OwfCommit.Simulation.CanonicalSimulator
import OwfCommit.Quantum.KrausEquality
import OwfCommit.Circuits.Gates.PhysicalGateSupport

/-! Interpret the emitted forward word on its own workspace. Agreement of the
measured successful branch is independent of the choice and number of Kraus labels. -/
namespace OwfCommit.PhysicalWorkspace
open ClassicalInteraction GuessCircuitCost Matrix RewindCircuit SimulatorCost
open CanonicalFlagCoordinates CanonicalPhaseWords FiniteFlagPhase FiniteGateSet
open scoped Classical Matrix.Norms.L2Operator
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure Program (d : ℕ) where
  bits : ℕ
  positive : 0 < bits
  forward : WireWord (Nat.clog 2 d + bits + 2)

namespace Program
variable {d : ℕ} (W : Program d)
abbrev p := Nat.clog 2 d
abbrev q := p (d := d) + W.bits + 2
abbrev work := d * 2^W.bits

abbrev block : GateStream.Block :=
  ⟨W.q,W.forward,matchWord (Nat.clog 2 d) W.bits W.positive,zeroWord (Nat.clog 2 d) W.bits⟩

noncomputable section
theorem capacity : W.work ≤ 2^W.q :=
  CanonicalFlagCoordinates.capacity (Nat.le_pow_clog Nat.one_lt_two d) W.bits

def E : Rect W.work (2^W.q) := QubitSubspace.inclusion W.capacity

@[simp] theorem gram : W.Eᴴ * W.E = 1 := QubitSubspace.gram _

def restricted : Operator W.work := W.Eᴴ * (run W.forward * W.E)

/-- Forward evolution on a valid private-register input stays in the allocated register. -/
def Preserves : Prop := run W.forward * W.E = W.E * W.restricted

theorem checked (h : W.forward.all (PhysicalGateSupport.stepBlockCheck W.work) = true) : W.Preserves := by
  simpa only [Preserves,restricted,E,Matrix.mul_assoc] using
    PhysicalGateSupport.run_blockCheck W.capacity W.forward h

theorem unitary (h : W.Preserves) : W.restricted ∈ unitaryGroup (Fin W.work) ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  have u : (run W.forward)ᴴ * run W.forward = 1 :=
    Unitary.coe_star_mul_self (⟨_,mem_unitaryGroup_iff.mpr (run_unitary W.forward)⟩ : unitaryGroup (Fin (2^W.q)) ℂ)
  calc
    W.restrictedᴴ * W.restricted = (W.E * W.restricted)ᴴ * (W.E * W.restricted) := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc W.Eᴴ W.E, W.gram,Matrix.one_mul]
    _ = (run W.forward * W.E)ᴴ * (run W.forward * W.E) := by rw [h]
    _ = 1 := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (run W.forward),u,Matrix.one_mul,W.gram]

abbrev circuit (h : W.Preserves) : Circuit d where
  dilation := ⟨W.restricted,W.unitary h⟩
  workspace := 2^W.bits
  zero := PermutationDecoder.binary W.bits (fun _ => false)
  matchFlag j := (PermutationDecoder.binary W.bits).symm (finProdFinEquiv.symm j).2 ⟨0,W.positive⟩
  finish := OutputChannel.discard d (2^W.bits)


abbrev layout : Layout d where
  workspace := 2^W.bits
  zero := PermutationDecoder.binary W.bits (fun _ => false)
  matchFlag j := (PermutationDecoder.binary W.bits).symm (finProdFinEquiv.symm j).2 ⟨0,W.positive⟩
  finish := OutputChannel.discard d (2^W.bits)

@[simp] theorem layout_current (h : W.Preserves) :
    W.layout.circuit ⟨W.restricted,W.unitary h⟩ = W.circuit h := rfl

open private OwfCommit.CanonicalPhaseWords.active_address OwfCommit.CanonicalPhaseWords.workspaceZeros
  from OwfCommit.Circuits.Gates.CanonicalPhaseWords

theorem flags (h : W.Preserves) :
    RewindFlags.Flags (W.circuit h) W.E W.block.matchPhase W.block.zeroPhase := by
  let fit := Nat.le_pow_clog Nat.one_lt_two d
  change RewindFlags.Flags _ _ (matchWord _ _ _) (zeroWord _ _)
  rw [zeroWord_eq]
  apply RewindFlags.Flags.ofLayout
  · intro i j active
    rw [OwfCommit.CanonicalPhaseWords.active_address fit i j active]
    exact workBit_eq fit j ⟨0,W.positive⟩
  · intro i j active
    rw [OwfCommit.CanonicalPhaseWords.active_address fit i j active]
    exact cleanBit_eq fit j
  · intro i j active
    rw [OwfCommit.CanonicalPhaseWords.active_address fit i j active]
    exact OwfCommit.CanonicalPhaseWords.workspaceZeros fit j

theorem reverse_preserves (h : W.Preserves) :
    (run W.forward)ᴴ * W.E = W.E * W.restrictedᴴ := by
  have phys : (run W.forward)ᴴ * run W.forward = 1 :=
    Unitary.coe_star_mul_self (⟨_,mem_unitaryGroup_iff.mpr (run_unitary W.forward)⟩ : unitaryGroup (Fin (2^W.q)) ℂ)
  have small : W.restricted * W.restrictedᴴ = 1 := mem_unitaryGroup_iff.mp (W.unitary h)
  calc
    _ = (run W.forward)ᴴ * (W.E * (W.restricted * W.restrictedᴴ)) := by rw [small,Matrix.mul_one]
    _ = W.E * W.restrictedᴴ := by rw [← Matrix.mul_assoc W.E,← h,← Matrix.mul_assoc,← Matrix.mul_assoc,phys,Matrix.one_mul]

/-- The concrete five-pass word, including the actual adjoint, agrees with
the compressed circuit on every initialized column. -/
theorem rewind (h : W.Preserves) :
    run (G := gates) (RoundGenerator.assembled W.block).word * (W.E * (W.circuit h).Z) =
      W.E * (W.circuit h).rewind := by
  let C := W.circuit h
  have f : run W.forward * W.E = W.E * C.U := h
  have b : (run W.forward)ᴴ * W.E = W.E * C.Uᴴ := W.reverse_preserves h
  have flags := W.flags h
  have m := flags.match_exact
  have z := flags.zero_exact
  rw [RoundGenerator.assembled_word]
  simp only [run_append,run_backward]
  change (run W.forward * (run W.block.zeroPhase * ((run W.forward)ᴴ * (run W.block.matchPhase * run W.forward)))) *
      (W.E * C.Z) = W.E * C.rewind
  rw [Circuit.rewind,Circuit.forward]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ W.E, f, Matrix.mul_assoc, ← Matrix.mul_assoc (run W.block.matchPhase) W.E,m,
    Matrix.mul_assoc,← Matrix.mul_assoc (run W.forward)ᴴ W.E,b,Matrix.mul_assoc,
    ← Matrix.mul_assoc (run W.block.zeroPhase) W.E,z,Matrix.mul_assoc,← Matrix.mul_assoc (run W.forward) W.E,f,Matrix.mul_assoc]

/-- The final operations discard the physical workspace on the accessible
register. No branch tests whether an invalid padded coordinate was reached. -/
def columns (h : W.Preserves) : Rect d W.work :=
  W.Eᴴ * (run (G := gates) (RoundGenerator.assembled W.block).word * (W.E * (W.circuit h).Z))

theorem columns_eq (h : W.Preserves) : W.columns h = (W.circuit h).rewind := by
  rw [columns,W.rewind h,← Matrix.mul_assoc,W.gram,Matrix.one_mul]

def instrument (h : W.Preserves) : Instrument Unit d where
  rank _ := 2^W.bits
  kraus _ j := (OutputChannel.discard d (2^W.bits)).kraus j * W.columns h
  complete := by rw [W.columns_eq h]; exact (W.circuit h).instrument.complete

theorem instrument_eq (h : W.Preserves) : W.instrument h = (W.circuit h).instrument := by
  unfold instrument
  simp only [W.columns_eq h]
  rfl

end
end Program
end OwfCommit.PhysicalWorkspace
