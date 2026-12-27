import OwfCommit.Simulation.Coherent.Load
import OwfCommit.Machines.GateStreams.Law

/-!
# A gate list fixed before the classical input is supplied

The first q qubits are arbitrary quantum data. Next come m read-only
input qubits. The work space, the bank of selectors and two scratch
wires are initialized to zero. The same gate list computes the masks,
runs the selected word and erases the masks on every classical input.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open CoherentSimulationPlace (Map)
open ReversibleOWF (qubits capacity compileAtWidth)
open VerifierInputWalk (Steps)
open CircuitWiring (rename)
open GateStreamCodeLayer (sizeOfBank layer)
open FiniteGateSet (basis)
open CHVStartupWirePadding (pairBasis)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A clean basis input following the data register. -/
def input {m : ℕ} (q a : ℕ) (x : Bits m) :
    Fin (2^q) ↪ Fin (2^(q+(m+a))) where
  toFun i := pairBasis q (m+a) (i,basis _ (Fin.append x (fun _ : Fin a => false)))
  inj' _ _ eq := congrArg Prod.fst ((pairBasis _ _).injective eq)

variable (M : Machine) (q m t : ℕ)

abbrev work := (M.fuel m+1)*ReversibleTransducerStep.width M.program (capacity M m)
abbrev extra := work M m + sizeOfBank q t + 2
abbrev width := q + (m + extra M q m t)

def computeMap : Map := .skip q (.use (qubits M m (sizeOfBank q t)) .stop)
def switchMap : Map := .use q (.skip (m + work M m) (.use (sizeOfBank q t + 2) .stop))

theorem compute_width : (computeMap M q m t).width = qubits M m (sizeOfBank q t) := by
  simp [computeMap,Map.width]

theorem compute_span : (computeMap M q m t).span ≤ width M q m t := by
  have eq : qubits M m (sizeOfBank q t) = m + work M m + sizeOfBank q t + 1 := rfl
  simp only [computeMap,Map.span,width,extra,eq]
  omega

theorem switch_width : (switchMap M q m t).width = q + sizeOfBank q t + 2 := by
  simp only [switchMap,Map.width]
  omega

theorem switch_span : (switchMap M q m t).span ≤ width M q m t := by
  simp only [switchMap,Map.span,width,extra]
  omega

def compute : Steps (width M q m t) :=
  rename ((computeMap M q m t).wire (compute_width M q m t) (compute_span M q m t))
    (compileAtWidth M m (sizeOfBank q t))

def execute : Steps (width M q m t) :=
  rename ((switchMap M q m t).wire (switch_width M q m t) (switch_span M q m t))
    (layer q t)

def fixed : Steps (width M q m t) :=
  compute M q m t ++ execute M q m t ++ compute M q m t

end
end OwfCommit.CircuitBasis
