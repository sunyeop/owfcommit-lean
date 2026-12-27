import OwfCommit.Circuits.Inverters.OWF
import OwfCommit.Circuits.Embedding.BasisModel
import OwfCommit.Circuits.Embedding.BasisBorn
import OwfCommit.Circuits.Embedding.BasisPrepare

/-!
# Inversion with a unary-generated unitary circuit

The readout ignores all ancillas. A single measurement samples the data,
even when the input or ancillary registers have become entangled with it.
-/
namespace OwfCommit.CircuitBasis

open VerifierInputWalk (Steps)
open UniformInverter (Readout zeroBasis)
open CircuitInverter (Evaluated)
open SimulatorCost (run run_append)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d : ℕ → ℕ}

namespace Family
variable (B : Family d)

def initial (n : ℕ) (y : Bits (d n)) : Bits (ports d B.reserve n) :=
  payload (d := d) (c := B.reserve) n y (fun _ => false)

def run : InverterLaw d := fun n y =>
  ((born (B.data n) (B.ancilla n) (B.initial n y) (B.word n)).map
    (front (B.data n) (ports d B.reserve n) (B.ancilla n))).map (B.readout.read n (B.data n))

theorem invalid (n : ℕ) (y : Bits (d n)) (bad : ¬ B.readout.Fits n (B.data n)) :
    B.run n y = PMF.pure none := by
  have h : B.readout.read n (B.data n) = fun _ => none := by
    funext i
    simp [Readout.read,bad]
  rw [run,h]
  exact PMF.map_const ..

end Family

def OneWay (f : FunctionFamily d) : Prop :=
  ∀ B : Family d, Negligible (inversionProbability f B.run)

def OWF (f : FunctionFamily d) : Prop := Evaluated f ∧ OneWay f

/-- Physical X initialization agrees with supplying the same basis input. -/
theorem prepared {q m a : ℕ} (x : Bits m) (w : Steps (q+(m+a))) :
    UniformInverter.born (prepare q a x ++ w) = born q a x w := by
  ext j
  rw [UniformInverter.born_apply,born_apply,run_append,Matrix.mul_apply]
  simp only [prepare_entry,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end
end OwfCommit.CircuitBasis
