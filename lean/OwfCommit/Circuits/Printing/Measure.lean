import OwfCommit.Circuits.Printing.Feed
import OwfCommit.Circuits.Printing.Compile
import OwfCommit.Circuits.Ancillas.SenderMeasured

/-!
# Terminal measurement after length-uniform compilation

The input is a private register followed by zero wires. Projecting the
suffix after the circuit leaves the private prefix, including its
entanglement with the reference, on every single outcome.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction Matrix
open CircuitDefer (Program Valid E blank)
open FreshAncilla (volume suffix slice operator_record operator_outside)
open CircuitFreshSender (embedWork)
open CircuitSimulatorSource (act act_mul)
open CHVStartupWirePadding (pairBasis)
open RewindCircuit (Rect)

open private OwfCommit.FreshAncilla.entry from OwfCommit.Circuits.Ancillas.Port

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 2800

variable {q w s r : ℕ}

def zeroIn (q w s : ℕ) : Rect (2^q) (2^(q+w+s+2)) :=
  E (q+w) (blank s) * embedWork q (0 : Fin (2^w))

def cut (q w s : ℕ) (b : Fin (2^(w+s+2))) : Rect (2^(q+w+s+2)) (2^q) :=
  fun i j => if j = Fin.cast (volume q w s).symm (finProdFinEquiv (i,b)) then 1 else 0

def measured (F : Family) (v : Message) (w s : ℕ) (b : Fin (2^(w+s+2)))
    (ρ : JointOperator (2^q) r) :=
  (F.apply v (act (zeroIn q w s) ρ)).map fun σ => act (cut q w s b) σ

variable (A : Program (q+w) s)

theorem cut_factor (b : Fin (2^(w+s+2))) :
    cut q w s b * (SimulatorCost.run (CircuitDefer.compile A) * zeroIn q w s) =
      FreshAncilla.operator A b := by
  rw [zeroIn,← Matrix.mul_assoc (SimulatorCost.run _)]
  ext i j : 1
  rw [OwfCommit.FreshAncilla.entry]
  simp only [Matrix.mul_apply,cut,embedWork,ProverResponseLaw.insert,
    Function.Embedding.coeFn_mk,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable {W : Writer} {F : Family} {v : Message} (h : Implements W F)
    (e : W.output v = (deferred A).packet.code)

include h e in
theorem measured_eq (b : Fin (2^(w+s+2))) (ρ : JointOperator (2^q) r) :
    measured F v w s b ρ = some (act (FreshAncilla.operator A b) ρ) := by
  rw [measured,h.exact v (deferred A) e,deferred_apply,Option.map_some]
  rw [← act_mul,← act_mul,Matrix.mul_assoc,cut_factor]

include h e in
theorem history (ok : Valid A) (u : Fin (2^w)) (z : Bits s) (ρ : JointOperator (2^q) r) :
    measured F v w s (suffix u z) ρ = some (act (slice A u z) ρ) := by
  rw [measured_eq A h e,operator_record A ok]

include h e in
theorem outside (ok : Valid A) (b : Fin (2^(w+s+2))) (bad : ∀ u z, b ≠ suffix u z)
    (ρ : JointOperator (2^q) r) :
    measured F v w s b ρ = some 0 := by
  rw [measured_eq A h e,operator_outside A ok b bad]
  simp [act]

end
end OwfCommit.PrintedCircuit.Static
