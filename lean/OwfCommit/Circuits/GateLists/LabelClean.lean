import OwfCommit.Circuits.GateLists.LabelBounds
import OwfCommit.Circuits.GateLists.LabelAdjoint
import OwfCommit.Circuits.GateLists.Classical

/-!
# Computing and erasing the opening label without measuring the index

One length-uniform Cslib circuit family serves all security parameters,
transcripts and control states. The inverse is obtained by a second
unary circuit generator. A column keeps the public prefix and the
original index, so equal labels never merge two input columns.
-/
namespace OwfCommit.CircuitLabel

open Matrix
open FrontierCircuit (Device operator)
open FrontierCircuit.Control (Static)
open CircuitClassical (data Correct columns slot source target read)
open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open WordAlgorithmGrowth (Poly)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

structure Implementation (A : Device) where
  capacity : ℕ → ℕ
  array : Static (data capacity)
  correct : Correct (evaluate A) capacity array

theorem implemented (A : Device) : Nonempty (Implementation A) := by
  obtain ⟨c,B,h⟩ := CircuitClassical.compile (evaluate A) (polynomial A)
  exact ⟨c,B,h⟩

namespace Implementation
variable {A : Device} (L : Implementation A) (n : ℕ) (t : Transcript) (c : Message) (p : ℕ)

abbrev size (n p : ℕ) := L.array.wires (width A n p)
abbrev forward (n p : ℕ) := L.array.atSize (width A n p)
abbrev reverse (n p : ℕ) := inverseCircuit L.array (width A n p)

def index (A : Device) (n : ℕ) (t : Transcript) (c : Message) (p : ℕ) :
    Fin (2^p) ↪ Fin (2^width A n p) where
  toFun i := basis _ (wires A n t c i)
  inj' _ _ eq := wires_injective A n t c p ((basis _).injective eq)

def clean : Fin (2^p) ↪ Fin (2^L.size n p) :=
  (index A n t c p).trans (columns L.array (width A n p) (fun _ => zeroBasis _))

def written : Fin (2^p) ↪ Fin (2^L.size n p) :=
  (index A n t c p).trans
    (columns L.array (width A n p) (slot (evaluate A) L.capacity (width A n p)))

theorem clean_at (i : Fin (2^p)) : L.clean n t c p i =
    source L.array (width A n p) (wires A n t c i) := by
  simp only [clean,index,columns,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply]
  rfl

theorem written_at (i : Fin (2^p)) : L.written n t c p i =
    target (evaluate A) L.array (width A n p) (wires A n t c i) := by
  simp only [written,index,columns,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply]
  rfl

/-- The first wire itself is the bit. It does not require decoding
the witness or looking at the retained opening index. -/
def bit (n p : ℕ) (j : Fin (2^L.size n p)) : Bool := (raw j).headD false

def witness (n p : ℕ) (j : Fin (2^L.size n p)) : Message :=
  (read L.array (width A n p) ((basis _).symm j)).drop 1

theorem bit_at (i : Fin (2^p)) :
    L.bit n p (L.written n t c p i) = (A.denote.label n t c i.val).1 := by
  rw [bit,raw,L.written_at,CircuitClassical.target_desc,CircuitClassical.output,
    evaluate_wires,List.ofFn_succ]
  rfl

theorem witness_at (i : Fin (2^p)) :
    L.witness n p (L.written n t c p i) = (A.denote.label n t c i.val).2 := by
  rw [witness,L.written_at,L.correct.read_eq,evaluate_wires]
  rfl

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

theorem compute :
    operator (L.forward n p) * insert (L.clean n t c p) = insert (L.written n t c p) := by
  ext j i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,L.clean_at]
  change operator _ j _ = if j = L.written n t c p i then 1 else 0
  rw [L.written_at]
  exact L.correct.entry _ _ _

theorem erase :
    operator (L.reverse n p) * insert (L.written n t c p) = insert (L.clean n t c p) := by
  rw [← L.compute n t c p,← Matrix.mul_assoc,undo_left,Matrix.one_mul]

theorem isometries :
    (insert (L.clean n t c p))ᴴ * insert (L.clean n t c p) = 1 ∧
    (insert (L.written n t c p))ᴴ * insert (L.written n t c p) = 1 :=
  ⟨OwfCommit.ProverResponseLaw.insert_isometry _,OwfCommit.ProverResponseLaw.insert_isometry _⟩

/-- No basis measurement occurs in this identity. The reference system
may be arbitrarily entangled with the opening register. -/
theorem joint (r : ℕ) (ρ : Operator (2^p*r)) :
    let U := extend r (operator (L.forward n p))
    let E := extend r (insert (L.clean n t c p))
    let F := extend r (insert (L.written n t c p))
    U * (E * ρ * Eᴴ) * Uᴴ = F * ρ * Fᴴ := by
  dsimp only
  rw [← L.compute n t c p,extend_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem erase_joint (r : ℕ) (ρ : Operator (2^p*r)) :
    let V := extend r (operator (L.reverse n p))
    let E := extend r (insert (L.clean n t c p))
    let F := extend r (insert (L.written n t c p))
    V * (F * ρ * Fᴴ) * Vᴴ = E * ρ * Eᴴ := by
  dsimp only
  rw [← L.erase n t c p,extend_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Size counts both directions, including the work qubits in each. -/
def cost (n : ℕ) := L.array.size (extent A n) + (undo L.array).size (extent A n)

theorem cost_eq (n : ℕ) : L.cost n = 2 * L.array.size (extent A n) := by
  rw [cost,undo_size,two_mul]

theorem cost_poly : Poly id L.cost :=
  (L.array.polynomial.compose (a := extent A) (extent_poly A)).add
    ((undo L.array).polynomial.compose (a := extent A) (extent_poly A))

end Implementation
end
end OwfCommit.CircuitLabel
