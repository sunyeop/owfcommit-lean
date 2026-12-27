import OwfCommit.Model.ClassicalMessageTheorem

/-! The abstract computational and sender signatures permit an empty
quantum program class and an empty class of efficient protocols. This
example isolates the model assumptions used by the operational reductions. -/
namespace OwfCommit.UniformMachineBoundary

def constantFamily : FunctionFamily (fun _ => 1) := fun _ _ _ => false

def emptyInverterModel : ComputationModel (fun _ => 1) where
  ClassicalP := Unit
  eval _ := constantFamily
  UniformQPT := Empty
  run program := nomatch program

def noEfficientProtocols : SenderSemantics where
  uniformClassicalP _ := False
  Attack := Empty
  openingTest _ attack := nomatch attack

theorem abstract_owf : IsPostQuantumOWF emptyInverterModel constantFamily where
  outputLength := ⟨1,0,by simp⟩
  computable := ⟨(),rfl⟩
  oneWay program := nomatch program

theorem not_mainClaim_of_no_efficiency {d : ℕ → ℕ} {M : ComputationModel d}
    {f : FunctionFamily d} {E : ExecutionModel} (hf : IsPostQuantumOWF M f)
    (noEfficiency : ∀ P, ¬ E.uniformClassicalP P) : ¬ MainClaim M E := by
  intro claim
  obtain ⟨P,efficient,_,_,_⟩ := claim f hf
  exact noEfficiency P efficient

theorem abstract_counterexample :
    ∃ (M : ComputationModel (fun _ => 1)) (B : SenderSemantics) (f : FunctionFamily (fun _ => 1)),
      Nonempty M.ClassicalP ∧ IsEmpty M.UniformQPT ∧
      (∀ P, ¬ B.uniformClassicalP P) ∧ IsPostQuantumOWF M f ∧ ¬ MainClaim M B.execution :=
  ⟨emptyInverterModel,noEfficientProtocols,constantFamily,⟨()⟩,⟨Empty.elim⟩,fun _ => id,
    abstract_owf,not_mainClaim_of_no_efficiency abstract_owf (fun _ => id)⟩

end OwfCommit.UniformMachineBoundary
