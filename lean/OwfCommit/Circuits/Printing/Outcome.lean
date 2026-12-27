import OwfCommit.Circuits.Printing.Adaptive
import OwfCommit.Circuits.Ancillas.SourceNative
import OwfCommit.Circuits.Ancillas.SourcePort

/-!
# Outcome probabilities and retained states for the first request

The distribution on the physical suffix is computed directly by the
Born rule. On a nonzero outcome the subnormalized private state is the
mass times the state carried into the prover's next call.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction Matrix
open CircuitSimulatorSource (act)
open CircuitFreshSource (Source)
open FreshAncilla (address suffix results action)
open SharedOpening (blankState)
open WordAlgorithmPair (pack)
open scoped Kronecker ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 2900

def forgetOne {d : ℕ} (ρ : JointOperator d 1) : Operator d :=
  ρ.submatrix (fun i => (i,0)) (fun j => (j,0))

theorem forget_act {d : ℕ} (K ρ : Operator d) :
    forgetOne (act K (ρ ⊗ₖ (1 : Operator 1))) = K * ρ * Kᴴ := by
  rw [act,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,one_mul,one_mul]
  ext i j : 1
  simp [forgetOne,kroneckerMap_apply]

namespace Initial

def input (n : ℕ) := pack n (CircuitAdaptiveSource.request n)

def density (F : Family) (q w s n : ℕ) (z : Fin (2^(w+s+2))) : Operator (2^q) :=
  ((measured F (input n) w s z
    ((blankState (0 : Fin (2^q))).density ⊗ₖ (1 : Operator 1))).map forgetOne).getD 0

def mass (F : Family) (q w s n : ℕ) (z : Fin (2^(w+s+2))) : ℝ≥0∞ :=
  ENNReal.ofReal (density F q w s n z).trace.re

variable {B : Source} {F : Family}
  (h : Realizes id CircuitAdaptiveSource.request B.operations F)
  (n : ℕ)

local notation "q₀" => B.data n
local notation "w₀" => B.work n
local notation "s₀" => B.records n

include h

theorem initial (i : B.Outcome n) :
    density F q₀ w₀ s₀ n (B.index n i) =
      ∑ j, (B.measure n).instrument.kraus i j * (blankState 0).density *
        ((B.measure n).instrument.kraus i j)ᴴ := by
  dsimp only [density,input,Source.index,address]
  erw [h.recorded n,Option.map_some,Option.getD_some,forget_act]
  simp only [Source.measure,action,Finset.univ_unique,Finset.sum_singleton]

theorem weight (i : B.Outcome n) :
    mass F q₀ w₀ s₀ n (B.index n i) = B.law n i := by
  rw [mass,initial h,Source.law,SourceStopExecution.Quantum.law_apply]

theorem retained (i : B.Outcome n) :
    density F q₀ w₀ s₀ n (B.index n i) =
      (B.law n i).toReal • (B.posterior n i).density := by
  rw [initial h,Source.law,Source.posterior,SourceStopExecution.Quantum.posterior_weight]

theorem zero (z : Fin (2^(w₀+s₀+2))) (bad : z ∉ Set.range (B.index n)) :
    mass F q₀ w₀ s₀ n z = 0 := by
  have avoid : ∀ a b, z ≠ suffix a b := by
    intro a b e
    apply bad
    refine ⟨(results _ _).symm (a,b),?_⟩
    rw [Source.index,address,Equiv.apply_symm_apply,e]
  erw [mass,density,h.outside n z avoid]
  simp [forgetOne]

end Initial
end
end OwfCommit.PrintedCircuit.Static
