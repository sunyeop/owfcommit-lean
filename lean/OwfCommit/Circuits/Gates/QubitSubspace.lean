import OwfCommit.Arguments.Graph.ProverResponseLaw

/-! Place a finite logical register in the first basis coordinates of a qubit register. -/
namespace OwfCommit.QubitSubspace
open Matrix
noncomputable section
set_option quotPrecheck false

open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

def inclusion {w q : ℕ} (fit : w ≤ 2^q) : RewindCircuit.Rect w (2^q) :=
  ProverResponseLaw.insert (Fin.castLEEmb fit)

@[simp] theorem gram {w q : ℕ} (fit : w ≤ 2^q) : (inclusion fit)ᴴ * inclusion fit = 1 :=
  OwfCommit.ProverResponseLaw.insert_isometry _

theorem entry {w q : ℕ} (fit : w ≤ 2^q) (a : Fin (2^q)) (i : Fin w) :
    inclusion fit a i = if a.val = i.val then 1 else 0 := by
  simp [inclusion,ProverResponseLaw.insert,Fin.ext_iff]

end
end OwfCommit.QubitSubspace
