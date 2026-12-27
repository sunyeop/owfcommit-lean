import OwfCommit.Circuits.Control.DeferGenerator
import OwfCommit.Circuits.Control.DeferAction

/-!
# Exact uniform deferral with an interactive private-memory port

The source has a fixed schedule of addressed finite words, computational
basis measurements, and a write-once NAND circuit for the classical
controls. A zero guard suppresses a word. Each measurement or Boolean
operation writes a distinct classical record, initially zero. Data
qubits may be measured, changed, and measured again.

The result is for one invocation, with arbitrary prior quantum memory,
classical input and reference. It supplies the equality needed to replace
such invocations, including the observer. This does not assert a compiler
for arbitrary adaptive Turing machines or arbitrary unitary gate sets.
-/
namespace OwfCommit.CircuitDefer

open Matrix ClassicalInteraction
open ProverInstruments (State)
open CircuitModel (machine Network Interface pair array)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport)
open StackProgramCode (Word)
open StackProgramCompose (Outputs)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (Poly)
open AdaptiveInstructionLayer (sector)
open GateStream (encode decode_size decode_encode)
open CircuitSimulatorMask (Access access_of_commands)
open CircuitBorn (widen widen_raw)
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.CircuitDefer.operator_entry from OwfCommit.Circuits.Control.DeferPort
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

section Padded
variable {q s Q : ℕ}

/-- The physical width and sweep count can be padded up to the same
public bound Q, independently of the measured data. -/
structure Layout (A : Program q s) (Q : ℕ) : Prop where
  width : q+s+2 ≤ Q
  depth : (compile A).length ≤ Q

theorem Layout.of_size (A : Program q s) (room : (packet A).size ≤ Q) : Layout A Q := by
  simp only [packet,GateStream.Block.size,List.length_nil,Nat.add_zero] at room
  constructor <;> omega

theorem path_entry (A : Program q s) (ok : Valid A) (h : Bits s) (i j : Fin (2^q)) :
    SimulatorCost.run (compile A) (sector q h i) (sector q (blank s) j) =
      path A h i j := by
  rw [← operator_record A ok h,OwfCommit.CircuitDefer.operator_entry,
    ← sector_cast,Fin.cast_cast,Fin.cast_refl]
  exact (OwfCommit.NativeResponseSectors.multiply_insert
    (SimulatorCost.run (compile A)) (sector q (blank s)) _ j).symm

def Layout.fixed {A : Program q s} (L : Layout A Q) : CircuitGates.Circuit Q :=
  array Q Q L.width (compile A)

theorem Layout.size {A : Program q s} (L : Layout A Q) :
    L.fixed.size ≤ Q * (10 * (Q+1)^3) :=
  L.fixed.size_le

/-- In the public Q-by-Q array, all spectator sectors agree and there is
no leakage between them. The initialized history column is exactly the
source adaptive branch, including its phase. -/
theorem Layout.entry {A : Program q s} (L : Layout A Q) (ok : Valid A)
    (h : Bits s) (i j : Fin (2^q)) (a b : Fin (2^(Q-(q+s+2)))) :
    L.fixed.matrix (pair L.width (sector q h i) a)
      (pair L.width (sector q (blank s) j) b) =
      if a = b then path A h i j else 0 := by
  rw [fixed,CircuitModel.array_entry _ _ L.depth,path_entry A ok]

end Padded

variable {X : Type} {r q s : X → ℕ} {u : X → Word}
    {A : ∀ x, Program (q x) (s x)} {out : ∀ x, Bits (s x) → Word}

theorem Uniform.padded (U : Uniform r u A) (h : Fits r u) {Q : X → ℕ}
    (L : ∀ x, Layout (A x) (Q x)) :
    Access r u (fun x => (L x).fixed) := by
  apply access_of_commands (w := fun x => widen (compile (A x)) (L x).width) Q
  simp only [widen_raw]
  exact U.forward h

/-- The first equality preserves the joint distribution of message,
classical control and quantum posterior. The second supplies the full
subnormalized joint operator for any set of reports, including abort. -/
structure Exact (r : X → ℕ) (u : X → Word) (A : ∀ x, Program (q x) (s x))
    (valid : ∀ x, Valid (A x)) (out : ∀ x, Bits (s x) → Word) (I : Interface) : Prop
    extends Implements r u A out I where
  law : ∀ x, ∀ ρ : State (2^q x), (I.act (r x) (2^q x) (u x)).run ρ =
    (action (A x) (valid x) (decodeReport ∘ out x)).run ρ
  reference : ∀ x (test : Option (Message × Message) → Bool) (d : ℕ)
    (σ : JointOperator (2^q x) d),
    selected (I.act (r x) (2^q x) (u x)) test σ =
      selected (action (A x) (valid x) (decodeReport ∘ out x)) test σ

theorem Implements.exact {I : Interface} (H : Implements r u A out I)
    (valid : ∀ x, Valid (A x)) : Exact r u A valid out I where
  toImplements := H
  law x ρ := act_run _ _ ρ I _ _ _ (H.load x) (H.read x)
  reference x test _ σ := act_selected _ _ I _ _ _ (H.load x) (H.read x) test σ

/-- A single pair of programs for every size. The network and the stack
programs agree with the same adaptive source, not only with each other.
The public budget of the NAND and quantum arrays includes disabled sites. -/
structure Compiled (r : X → ℕ) (u : X → Word) (A : ∀ x, Program (q x) (s x))
    (valid : ∀ x, Valid (A x)) (out : ∀ x, Bits (s x) → Word) (P : Hardware) : Prop where
  writes : ∀ x, Outputs P.gates (r x) (u x) (encode (packet (A x)))
  layout : ∀ x, Layout (A x) ((Network.ofHardware P).gates.limit (r x))
  enables : Access r u (fun x => (layout x).fixed)
  stack : Exact r u A valid out (machine P)
  network : Exact r u A valid out (Network.ofHardware P).denote
  polynomial : Poly id (Network.ofHardware P).budget

/-- Uniform finite-gate measurement deferral. The assumptions only ask
for the source widths, indexed instructions, write-once check and an
observer for the original history. No target generator is assumed. -/
theorem compile_uniform (U : Uniform r u A) (h : Fits r u)
    (valid : ∀ x, Valid (A x)) (D : Observer r u out) :
    ∃ P : Hardware, Compiled r u A valid out P := by
  obtain ⟨P,writes,stack,network⟩ := U.implement h D
  have layout (x) : Layout (A x) ((Network.ofHardware P).gates.limit (r x)) := by
    apply Layout.of_size
    apply (decode_size (decode_encode _)).trans
    obtain ⟨a,ran,ans⟩ := writes x
    have bounds := P.gates.run_bounds ran
    rw [← ans,Network.ofHardware,CircuitBoolean.Clock.compile_limit]
    exact bounds.1.trans bounds.2
  exact ⟨P,writes,layout,U.padded h layout,stack.exact valid,network.exact valid,
    (Network.ofHardware P).polynomial⟩

end OwfCommit.CircuitDefer
