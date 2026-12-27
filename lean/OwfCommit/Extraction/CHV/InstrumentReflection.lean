import OwfCommit.Binding.ResponseReflection

/-! A reversible sender query exchanges its reserved blank and its coherent
reply columns. These spaces are orthogonal because every reply, including
abort, has a live fine-outcome record. -/
namespace OwfCommit.CHVInstrumentReflection
open ClassicalInteraction InstrumentDilation Matrix RewindCircuit
noncomputable section
open private OwfCommit.RewindCircuit.initialize_adjoint_mul from OwfCommit.Simulation.RewindCircuit

variable {Ω : Type} [Fintype Ω] {d : ℕ} (I : Instrument Ω d)
local notation "J" => zeroEmbedding d (blank I)
local notation "V" => embed I

theorem blank_orthogonal : Jᴴ * V = 0 := by
  ext i j : 1
  have entry : (finProdFinEquiv (i,blank I)) = coordinate I (i,none) := rfl
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (finProdFinEquiv (i,blank I)) (Finset.mem_univ _)]
  · simp [zeroEmbedding,entry,embed_coordinate]
  · intro k _ off
    simp [Matrix.conjTranspose_apply,zeroEmbedding,off]

/-- This specifies the query on every input to a rewind, including dirty work registers. -/
def gate : Matrix.unitaryGroup (Fin (d*workspace I)) ℂ :=
  ResponseReflection.gate J V (OwfCommit.RewindCircuit.initialize_adjoint_mul d _)
    (embed_isometry I) (blank_orthogonal I)

theorem initialized : (gate I).val * J = V :=
  ResponseReflection.initialized J V (OwfCommit.RewindCircuit.initialize_adjoint_mul d _) (blank_orthogonal I)

theorem undo : (gate I).val * V = J :=
  ResponseReflection.undo J V (embed_isometry I) (blank_orthogonal I)

theorem hermitian : (gate I).valᴴ = (gate I).val := ResponseReflection.hermitian J V

theorem on_complement {w : ℕ} (X : Rect w (d*workspace I)) (hJ : Jᴴ * X = 0) (hV : Vᴴ * X = 0) :
    (gate I).val * X = X := ResponseReflection.fixed J V X hJ hV

end
end OwfCommit.CHVInstrumentReflection
