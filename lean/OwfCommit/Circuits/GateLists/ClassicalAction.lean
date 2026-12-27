import OwfCommit.Circuits.GateLists.ClassicalEmitter

/-!
# Coherent execution of a classical word function in Cslib circuits

The source and target columns retain the input, including for functions
with many preimages. The operator equality allows an arbitrary reference,
and all auxiliary wires are returned to zero before any measurement.
-/
namespace OwfCommit.CircuitClassical

open Cslib.Quantum (Circuit)
open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open CircuitBasis (input)
open FrontierCircuit (operator alphabet)
open FrontierCircuit.Control (Static ofGenerated)
open UniformTuringMachine (Polynomial)
open WordAlgorithmGrowth (Poly)
open CHVStartupWirePadding (pairBasis)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

/-- The size charge includes wires and placed gates. The same
polynomial-time unary writer handles all input lengths. -/
structure Correct (f : Message → Message) (c : ℕ → ℕ) (B : Static (data c)) : Prop where
  bound : ∀ w, (f w).length ≤ c w.length
  entry : ∀ n (x : Bits n) (j : Fin (2^B.wires n)),
    operator (B.atSize n) j (source B n x) = if j = target f B n x then 1 else 0
  polynomial : Poly id B.size
  gates : ∀ n, Circuit.IsOver alphabet (B.atSize n)

def Computes (f : Message → Message) : Prop :=
  ∃ (c : ℕ → ℕ) (B : Static (data c)), Correct f c B

theorem compile (f : Message → Message) (h : Polynomial List.length id f) : Computes f := by
  obtain ⟨D,bound,ok⟩ :=
    CircuitBoolean.of_computes ((UniformTuringMachine.computes_iff f).mp h)
  obtain ⟨B,yes,cost,gates⟩ :=
    FrontierCircuit.Control.compile (ofGenerated (issued f D.capacity) (generated f D ok))
  exact ⟨D.capacity,B,bound,implemented_entry yes,cost,gates⟩

variable {c : ℕ → ℕ} {f : Message → Message} {B : Static (data c)}

theorem Correct.decode (h : Correct f c B) (n : ℕ) (x : Bits n) :
    CircuitNP.decode (List.ofFn ((basis _).symm (slot f c n x))) = f (List.ofFn x) :=
  slot_decode f c h.bound n x

/-- Embed the n-qubit input, allowing the output field to depend on x. -/
def columns (B : Static (data c)) (n : ℕ) (v : Bits n → Fin (2^data c n)) :
    Fin (2^n) ↪ Fin (2^B.wires n) where
  toFun j := input (data c n) (B.extra n) ((basis n).symm j) (v ((basis n).symm j))
  inj' i j h := by
    have e := congrArg Prod.snd ((pairBasis (data c n) (n+B.extra n)).injective h)
    have a := (basis (n+B.extra n)).injective e
    apply (basis n).symm.injective
    funext k
    simpa only [Fin.append_left] using congrFun a (Fin.castAdd (B.extra n) k)

def initial (B : Static (data c)) (n : ℕ) :=
  insert (columns B n (fun _ => zeroBasis _))

def result (f : Message → Message) (B : Static (data c)) (n : ℕ) :=
  insert (columns B n (slot f c n))

open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

theorem clean_isometries (f : Message → Message) (B : Static (data c)) (n : ℕ) :
    (initial B n)ᴴ * initial B n = 1 ∧ (result f B n)ᴴ * result f B n = 1 :=
  ⟨OwfCommit.ProverResponseLaw.insert_isometry _,OwfCommit.ProverResponseLaw.insert_isometry _⟩

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem Correct.action (h : Correct f c B) (n : ℕ) :
    operator (B.atSize n) * initial B n = result f B n := by
  ext i j : 1
  rw [initial,OwfCommit.NativeResponseSectors.multiply_insert]
  exact h.entry n ((basis n).symm j) i

theorem Correct.joint (h : Correct f c B) (n r : ℕ) (ρ : Operator (2^n*r)) :
    extend r (operator (B.atSize n)) * (extend r (initial B n) * ρ * (extend r (initial B n))ᴴ) *
        (extend r (operator (B.atSize n)))ᴴ =
      extend r (result f B n) * ρ * (extend r (result f B n))ᴴ := by
  rw [← h.action n,extend_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end
end OwfCommit.CircuitClassical
