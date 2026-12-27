import OwfCommit.Circuits.Interactions.ContinuationAction
import OwfCommit.Extraction.CHV.StartupWirePadding

/-!
# Adaptive instructions with temporary qubits

Only the first q qubits survive the invocation. The following w qubits
start in the zero state. Their final computational-basis outcome and
the s classical history bits are available to the classical observer.
-/
namespace OwfCommit.FreshAncilla

open ClassicalInteraction Matrix
open FiniteGateSet (basis)
open CircuitDefer (Program Valid compile record path)
open CHVStartupWirePadding (pairBasis)
open CircuitModel (physical)
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {q w s : ℕ} (A : Program (q+w) s)

def results (w s : ℕ) : Fin (2^w * 2^s) ≃ Fin (2^w) × Bits s :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (basis s).symm)

def bits (u : Fin (2^w)) (h : Bits s) : Bits (w+s) :=
  Fin.append ((basis w).symm u) h

def suffix (u : Fin (2^w)) (h : Bits s) : Fin (2^(w+s+2)) :=
  record (bits u h)

theorem volume (q w s : ℕ) : 2^(q+w+s+2) = 2^q * 2^(w+s+2) := by
  rw [← pow_add,← Nat.add_assoc,← Nat.add_assoc]

def native (A : Program (q+w) s) : SharedOpening.Word (2^q) (2^q) :=
  ⟨w+s+2,⟨fun i => finProdFinEquiv (i,0),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,volume q w s ▸ compile A⟩

noncomputable section

def port (A : Program (q+w) s) := physical (native A)

def operator (a : Fin (2^(w+s+2))) : Operator (2^q) :=
  MeasuredGateError.kraus (2^q) (2^(w+s+2)) (port A).columns a

/-- Independent source semantics. Take the initial zero work column
and the terminal work row of the original, measured path operator. -/
def slice (u : Fin (2^w)) (h : Bits s) : Operator (2^q) :=
  (path A h).submatrix (fun i => pairBasis q w (i,u)) (fun j => pairBasis q w (j,0))

end
end OwfCommit.FreshAncilla
