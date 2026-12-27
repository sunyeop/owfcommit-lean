import OwfCommit.Circuits.GateLists.LabelGenerator
import OwfCommit.Circuits.GateLists.LabelWire

/-!
# Loading the public field next to unknown input wires

The X gates only depend on the available classical input. The index,
possibly entangled with a reference, already occupies its own p wires.
All other wires may start at zero. The adjoint removes the public
field even after the protocol's accepted projection and bit test.
-/
namespace OwfCommit.CircuitLabel.Implementation

open Matrix
open FrontierCircuit (Device operator interpret operator_eq interpret_length isOver alphabet)
open CircuitClassical (data source source_desc columns)
open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open SimulatorCoinsInitWord (write write_length)
open ProverResponseLaw (insert)
open SimulatorCost (run backward run_backward)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {A : Device} (L : Implementation A) (n : ℕ) (t : Transcript)
    (c : Message) (p : ℕ)

def unfilled (A : Device) (n : ℕ) {p : ℕ} (i : Fin (2^p)) : Bits (width A n p) :=
  Fin.append (fun _ : Fin (offset A n) => false) ((basis p).symm i)

private theorem unfilled_list (i : Fin (2^p)) :
    List.ofFn (unfilled A n i) = List.replicate (offset A n) false ++ raw i := by
  rw [unfilled,List.ofFn_fin_append,List.ofFn_const]
  rfl

def blank : Fin (2^p) ↪ Fin (2^L.size n p) where
  toFun i := source L.array _ (unfilled A n i)
  inj' := by
    intro i j same
    have eq := congrArg raw same
    simp only [raw,source_desc,unfilled,List.ofFn_fin_append,List.append_cancel_right_eq,
      List.append_cancel_left_eq,List.ofFn_inj] at eq
    exact (basis p).symm.injective eq

theorem blank_desc (i : Fin (2^p)) :
    raw (L.blank n p i) =
      List.replicate (L.capacity (width A n p)+1) false ++
      (List.replicate (offset A n) false ++ raw i) ++
      List.replicate (L.array.extra (width A n p)) false := by
  change raw (source L.array _ (unfilled A n i)) = _
  rw [raw,source_desc,unfilled_list,data,Nat.zero_add,Nat.add_zero]

def loadWord := write (L.size n p) (data L.capacity (width A n p)) (publicWord A n t c)

def load := interpret (L.loadWord n t c p)
def unload := interpret (backward (L.loadWord n t c p))

theorem load_gates : Circuit.IsOver alphabet (L.load n t c p) ∧
    Circuit.IsOver alphabet (L.unload n t c p) := ⟨isOver _,isOver _⟩

theorem load_length : (L.load n t c p).length ≤ offset A n ∧
    (L.unload n t c p).length ≤ offset A n := by
  have bound : (L.loadWord n t c p).length ≤ offset A n :=
    (write_length _).trans_eq (public_length A n t c)
  simp only [load,unload,interpret_length,backward,List.length_map,List.length_reverse]
  exact ⟨bound,bound⟩

open private OwfCommit.SimulatorCoinsInit.write_column from OwfCommit.Simulation.Randomness.Init
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem load_action :
    operator (L.load n t c p) * insert (L.blank n p) = insert (L.clean n t c p) := by
  ext j i : 1
  rw [load,operator_eq,OwfCommit.NativeResponseSectors.multiply_insert]
  let pre := List.replicate (L.capacity (width A n p)+1) false
  let tail := raw i ++ List.replicate (L.array.extra (width A n p)) false
  obtain ⟨u,desc,h⟩ := OwfCommit.SimulatorCoinsInit.write_column
    ((basis _).symm (L.blank n p i)) pre (publicWord A n t c) tail (by
      change raw (L.blank n p i) = _
      simp only [pre,tail,L.blank_desc,public_length,List.append_assoc])
  have eq : u = (basis _).symm (L.clean n t c p i) := by
    apply List.ofFn_injective
    change List.ofFn u = raw (L.clean n t c p i)
    simp only [desc,pre,tail,L.clean_desc,List.append_assoc]
  have step := h [] j
  rw [eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply,List.append_nil,
    show pre.length = data L.capacity (width A n p) by simp [pre,data]] at step
  rw [loadWord,step,run,Matrix.one_apply]
  rfl

theorem unload_action :
    operator (L.unload n t c p) * insert (L.clean n t c p) = insert (L.blank n p) := by
  rw [← L.load_action n t c p,← Matrix.mul_assoc,unload,load,operator_eq,operator_eq,
    run_backward]
  have gram : (run (L.loadWord n t c p))ᴴ * run (L.loadWord n t c p) = 1 := by
    rw [← operator_eq]
    exact Unitary.coe_star_mul_self (FrontierCircuit.Ports.unitary _)
  rw [gram,Matrix.one_mul]

theorem blank_branch (P : BitProtocol) (o : Option Bool) :
    operator (L.unload n t c p) * L.branch n t p P o * operator (L.load n t c p) *
      insert (L.blank n p) = insert (L.blank n p) * original A n t c p P o := by
  rw [Matrix.mul_assoc,L.load_action,Matrix.mul_assoc,L.branch_clean,
    ← Matrix.mul_assoc,L.unload_action]

end
end OwfCommit.CircuitLabel.Implementation
