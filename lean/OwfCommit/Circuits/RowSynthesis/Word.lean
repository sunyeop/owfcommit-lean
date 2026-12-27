import OwfCommit.Circuits.MeasuredPrograms.Local

/-! Convert an addressed chronological list to the standard physical
word with a private memory prefix. Matrix entries use the same bit
order as the measured environment. -/
namespace OwfCommit.RowSynthesisWord

open Matrix SimulatorCost ClassicalInteraction VerifierInputWalk
open FiniteGateSet CoherentSimulationPad SharedOpening
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open CanonicalFlagCoordinates (basis_append_val)
open ProverResponseLaw (insert)
open private OwfCommit.GateStreamPaddingObservation.run_cast from OwfCommit.Circuits.Gates.GateStreamPaddingObservation
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {p e d : ℕ} (dim : 2^p = d) (l : Steps (p+e))

theorem width (dim : 2^p = d) (e : ℕ) : 2^(p+e) = d*2^e := by rw [pow_add,dim]

def typed (dim : 2^p = d) (e : ℕ) (l : Steps (p+e)) : Word d d :=
  ⟨e,⟨fun i => finProdFinEquiv (i,0),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩, (width dim e) ▸ l⟩

theorem length : (typed dim e l).gates.length = l.length := by
  have aux {a b : ℕ} (h : a = b) (w : List (Step gates a)) :
      (h ▸ w : List (Step gates b)).length = w.length := by subst b; rfl
  exact aux _ _

theorem port_val (i : Fin d) (x : Bits e) :
    Fin.cast (width dim e) (port dim x i) = finProdFinEquiv (i,basis e x) := by
  rw [port_basis]
  apply Fin.ext
  rw [Fin.val_cast,basis_append_val]
  simp only [memory,Equiv.apply_symm_apply,Fin.val_cast]
  change i.val * 2^e + (basis e x).val = (basis e x).val + 2^e*i.val
  ring

theorem entry (x : Bits e) (i j : Fin d) :
    MeasuredProgramLocal.block (typed dim e l) x i j =
      run l (port dim x i) (port dim (zeros e) j) := by
  rw [MeasuredProgramLocal.block,slice,AdaptiveVerifierBranch.wordKraus_entry]
  change run ((width dim e) ▸ l : List (Step gates (d*2^e))) (finProdFinEquiv (i,basis e x)) (finProdFinEquiv (j,0)) = _
  have blank := port_val dim j (zeros e)
  rw [CoherentSimulationPad.zero] at blank
  rw [← port_val dim i x, ← blank, OwfCommit.GateStreamPaddingObservation.run_cast]

theorem matrix (x : Bits e) :
    MeasuredProgramLocal.block (typed dim e l) x =
      (insert (port dim x))ᴴ * run l * insert (port dim (zeros e)) := by
  ext i j : 1
  rw [entry]
  simp [ProverResponseLaw.insert,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]

end
end OwfCommit.RowSynthesisWord
