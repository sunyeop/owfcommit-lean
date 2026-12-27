import OwfCommit.Circuits.Frontier.Control
import OwfCommit.Circuits.Embedding.BasisPrepare

/-!
# Writing a polynomial-time word function into a clean output register

The online writer knows the input and emits a sequence of X gates.
Its output width depends on the input length alone. Compiling this writer
to a length-uniform circuit makes it act coherently on an input register.
-/
namespace OwfCommit.CircuitClassical

open FiniteGateSet (basis)
open UniformInverter (zeroBasis)
open CircuitBasis (input input_desc prepare prepare_entry prepare_uniform)
open CircuitStandardControl (Operations Generated Query length bytes fit index describe)
open FrontierCircuit (operator operator_eq)
open FrontierCircuit.Control (Static Implements ofGenerated ofGenerated_eq)
open WordAlgorithmJoin (number plus)
open WordAlgorithmFlush (fits_of_computes)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

/-- The extra bit is an end marker. The two exterior pads have zero width. -/
abbrev data (c : ℕ → ℕ) (n : ℕ) := 0 + ((c n + 1) + 0)

def output (f : Message → Message) (c : ℕ → ℕ) (n : ℕ) (x : Bits n) : Bits (c n + 1) :=
  CircuitNP.seed (c n) (f (List.ofFn x))

def issued (f : Message → Message) (c : ℕ → ℕ) : Operations (data c) :=
  fun n x => prepare 0 0 (output f c n x)

def slot (f : Message → Message) (c : ℕ → ℕ) (n : ℕ) (x : Bits n) : Fin (2^(data c n)) :=
  input 0 0 (output f c n x) (zeroBasis 0)

theorem slot_desc (f : Message → Message) (c : ℕ → ℕ) (n : ℕ) (x : Bits n) :
    List.ofFn ((basis _).symm (slot f c n x)) = List.ofFn (output f c n x) := by
  rw [slot,input_desc]
  simp

theorem slot_decode (f : Message → Message) (c : ℕ → ℕ)
    (bound : ∀ w, (f w).length ≤ c w.length) (n : ℕ) (x : Bits n) :
    CircuitNP.decode (List.ofFn ((basis _).symm (slot f c n x))) = f (List.ofFn x) := by
  rw [slot_desc,output]
  have size : (f (List.ofFn x)).length ≤ c n := by simpa using bound (List.ofFn x)
  have decoded := CircuitNP.decode_seed (v := c n) (k := c n+1)
    (f (List.ofFn x)) (Nat.lt_succ_of_le size) le_rfl
  rwa [List.take_of_length_le (by rw [List.length_ofFn])] at decoded

theorem generated (f : Message → Message) (D : CircuitBoolean.Family)
    (correct : ∀ w, D.run w = List.ofFn (CircuitNP.seed (D.capacity w.length) (f w))) :
    Generated (issued f D.capacity) := by
  have U : WordAlgorithmCalc.Computes length bytes
      (fun x => List.ofFn (output f D.capacity x.1 x.2)) := by
    apply ((D.computes.restrict bytes).raise fit).output
    intro x
    have aux (w : Message) (i : ℕ) (e : w.length = i) :
        D.run w = List.ofFn (CircuitNP.seed (D.capacity i) (f w)) := by
      subst i
      exact correct w
    exact aux (List.ofFn x.2) x.1 List.length_ofFn
  have Z := number fit 0
  have D' := D.count fit index
  have G := prepare_uniform (m := fun x : Query => D.capacity x.1 + 1)
    (fun x => output f D.capacity x.1 x.2) fit Z D' Z U
  have written : WordAlgorithmCalc.Computes length bytes (describe (issued f D.capacity)) :=
    WordAlgorithmPair.mk fit (plus fit Z (plus fit D' Z)) G
  exact (CircuitTMReverse.transduces_iff _ _ _).mpr
    (WordAlgorithmRelease.machine written (fits_of_computes written fit))

variable {c : ℕ → ℕ} {f : Message → Message}

def source (B : Static (data c)) (n : ℕ) (x : Bits n) : Fin (2^B.wires n) :=
  input (data c n) (B.extra n) x (zeroBasis _)

def target (f : Message → Message) (B : Static (data c)) (n : ℕ) (x : Bits n) :
    Fin (2^B.wires n) :=
  input (data c n) (B.extra n) x (slot f c n x)

theorem source_desc (B : Static (data c)) (n : ℕ) (x : Bits n) :
    List.ofFn ((basis _).symm (source B n x)) =
      List.replicate (data c n) false ++ List.ofFn x ++ List.replicate (B.extra n) false := by
  rw [source,input_desc,zeroBasis,Equiv.symm_apply_apply,List.ofFn_const]

theorem target_desc (f : Message → Message) (B : Static (data c)) (n : ℕ) (x : Bits n) :
    List.ofFn ((basis _).symm (target f B n x)) =
      List.ofFn (output f c n x) ++ List.ofFn x ++ List.replicate (B.extra n) false := by
  rw [target,input_desc,slot_desc]

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem implemented_entry {B : Static (data c)} {G : Generated (issued f c)}
    (h : Implements B (ofGenerated (issued f c) G)) (n : ℕ) (x : Bits n)
    (j : Fin (2^B.wires n)) :
    operator (B.atSize n) j (source B n x) = if j = target f B n x then 1 else 0 := by
  have e := h n x
  rw [ofGenerated_eq,operator_eq] at e
  rw [source,← OwfCommit.NativeResponseSectors.multiply_insert (operator (B.atSize n))
    (input (data c n) (B.extra n) x) j (zeroBasis _),e,Matrix.mul_apply]
  have col (k : Fin (2^data c n)) : SimulatorCost.run (issued f c n x) k (zeroBasis _) =
      if k = slot f c n x then 1 else 0 := prepare_entry 0 0 (output f c n x) k
  simp only [col,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rfl

end
end OwfCommit.CircuitClassical
