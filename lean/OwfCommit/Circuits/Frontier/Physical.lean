import OwfCommit.Circuits.Frontier.Phase
import OwfCommit.Circuits.GateLists.Gates
import OwfCommit.OneWayness.UniformInverter

/-!
# Placing the five gate types and their adjoints

The chronological instruction list determines the wire addresses. Each
physical instruction maps to one placed gate in Frontier's `Circuit`,
preserving both width and order.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (GateCode PlacedGate Gate Circuit)
open FiniteGateSet (Local basis stepOf)
open VerifierInputWalk (Steps)
open CircuitGates (project emit emit_project)
open SimulatorCost (run step)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable {q : ℕ}

def shared (g : Local q) (c : GateCode) (h : raise g = some c) : PlacedGate q :=
  (GateCode.toPlacedGate? q c).get (GateCode.isSome_toPlacedGate?_iff.mpr (covers g c h))

theorem placed (g : Local q) (c : GateCode) (h : raise g = some c) :
    GateCode.toPlacedGate? q c = some (shared g c h) :=
  (Option.some_get _).symm

def basic : Local q → PlacedGate q
  | .h i => shared (.h i) ⟨true,i.val,[]⟩ rfl
  | .t i => phaseAt i
  | .x i => shared (.x i) ⟨false,i.val,[]⟩ rfl
  | .cnot a t e => shared (.cnot a t e) ⟨false,t.val,[a.val]⟩ rfl
  | .toffoli a b t u v w =>
    shared (.toffoli a b t u v w) ⟨false,t.val,[a.val,b.val]⟩ rfl

theorem basic_matrix (g : Local q) :
    (basic g).matrix.val = g.denote.val.submatrix (basis q) (basis q) := by
  have common_entry (l : Local q) (c : GateCode) (e : raise l = some c) :
      (shared l c e).matrix.val = l.denote.val.submatrix (basis q) (basis q) :=
    placement ((lower_iff c l).mpr e) (placed l c e)
  cases g with
  | t i => exact Matrix.ext (phase_entry i)
  | h | x | cnot | toffoli => exact common_entry _ _ rfl

def physical (s : UniformInverter.PhysicalStep q) : PlacedGate q :=
  let loc := project s
  if loc.2 then adjoint (basic loc.1) else basic loc.1

theorem physical_matrix (s : UniformInverter.PhysicalStep q) :
    (physical s).matrix.val = (step s).submatrix (basis q) (basis q) := by
  obtain ⟨⟨a,e,g⟩,b⟩ := s
  obtain rfl : a = q := Nat.pow_right_injective Nat.one_lt_two e
  cases b
  · exact basic_matrix g
  · change (adjoint (basic g)).matrix.val = (g.denote.valᴴ).submatrix _ _
    rw [adjoint_matrix,basic_matrix,conjTranspose_submatrix]

def interpret (w : Steps q) : Circuit q := w.map physical

theorem interpret_length (w : Steps q) : (interpret w).length = w.length :=
  by simp [interpret]

/--
The matrix of the placed circuit equals the chronological product of the
physical instructions.
-/
theorem interpret_matrix (w : Steps q) :
    (Circuit.matrix (interpret w)).val = (run w).submatrix (basis q) (basis q) := by
  induction w with
  | nil => simp [interpret,run,submatrix_one_equiv]
  | cons s w ih =>
    change (Circuit.matrix (physical s :: interpret w)).val = _
    rw [Circuit.matrix_cons,Submonoid.coe_mul,ih,physical_matrix,submatrix_mul_equiv,run]

/--
Placing the instructions preserves the probability of every
computational-basis outcome on each basis input.
-/
theorem interpret_measure (w : Steps q) (x y : Bits q) :
    Circuit.measure (interpret w) x y =
      ENNReal.ofReal (‖run w (basis q y) (basis q x)‖ ^ 2) := by
  rw [Circuit.measure_apply,Circuit.run,Circuit.eval,Cslib.Quantum.unitaryEquiv_apply]
  simp [mulVec,dotProduct,interpret_matrix]

end
end OwfCommit.FrontierCircuit
