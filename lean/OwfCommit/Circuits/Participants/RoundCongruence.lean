import OwfCommit.Circuits.Participants.Views

/-!
# Equality of observable repeated channels

Changing the size of a reply alphabet can change the number of Kraus
operators. Equality of the action on every joint operator suffices. It
survives arbitrary repetition and the embedding and discarding of the
statement register.
-/
namespace OwfCommit.CircuitModel

open ArgumentReduction RelationExecution ClassicalInteraction SequentialVerifier
open HamiltonianProtocol
open private OwfCommit.CompiledViews.wrap_apply
  OwfCommit.CompiledViews.sourceInstrument from OwfCommit.Simulation.CompiledViews

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2400

def SameChannel {d : ℕ} (A B : Private d) : Prop :=
  ∀ {r : ℕ} (ρ : JointOperator d r), A.branch () ρ = B.branch () ρ

namespace SameChannel

theorem sequence {m d : ℕ} (A B : Fin m → Private d) (h : ∀ i, SameChannel (A i) (B i)) :
    SameChannel (SequentialVerifier.sequence (List.ofFn A))
      (SequentialVerifier.sequence (List.ofFn B)) := by
  induction m with
  | zero =>
    intro r ρ
    simp only [List.ofFn_zero]
  | succ m ih =>
    intro r ρ
    rw [List.ofFn_succ,List.ofFn_succ,SequentialVerifier.sequence,SequentialVerifier.sequence,
      thenDo_branch,thenDo_branch,h 0]
    exact ih (fun i => A i.succ) (fun i => B i.succ) (fun i => h i.succ) _

theorem source {d : ℕ} (x : Message)
    {A B : Private (d * StatementRegister.width x)} (h : SameChannel A B) :
    SameChannel (OwfCommit.CompiledViews.sourceInstrument x d A)
      (OwfCommit.CompiledViews.sourceInstrument x d B) := by
  intro r ρ
  have e : jointToOperator ((OwfCommit.CompiledViews.sourceInstrument x d A).branch () ρ) =
      jointToOperator ((OwfCommit.CompiledViews.sourceInstrument x d B).branch () ρ) := by
    unfold OwfCommit.CompiledViews.sourceInstrument
    rw [OwfCommit.CompiledViews.wrap_apply,OwfCommit.CompiledViews.wrap_apply,h]
  ext i j
  simpa only [jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply] using
    congrFun (congrFun e (finProdFinEquiv i)) (finProdFinEquiv j)

theorem real {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    {U V : Schedule} {A : U.Verifier} {B : V.Verifier} (P : BitProtocol)
    (step : ∀ n h (g : Graph h) (C : Cycle h) d i,
      SameChannel (U.real A P n h g C d i) (V.real B P n h g C d i))
    (n : ℕ) (x w : Message) (d : ℕ) :
    SameChannel ((CompiledViews.model D U.model).real A P n x w d)
      ((CompiledViews.model D V.model).real B P n x w d) := by
  simp only [CompiledViews.model]
  cases D.translate n x w with
  | none => exact fun _ => rfl
  | some order => exact source x (sequence _ _ (step _ _ _ _ _))

theorem views {R : Relation} {U V : RelationViewModel}
    (A : U.Verifier) (B : V.Verifier) (S : U.Simulator) (T : V.Simulator)
    (P : BitProtocol) (n : ℕ) (X : TrueSample R)
    (actual : SameChannel (U.real A P n X.statement X.witness X.privateDim)
      (V.real B P n X.statement X.witness X.privateDim))
    (sim : SameChannel (U.simulated S P n X.statement X.privateDim)
      (V.simulated T P n X.statement X.privateDim)) :
    U.views P A S n X = V.views P B T n X := by
  unfold RelationViewModel.views
  dsimp only
  congr 1
  funext b
  cases b
  · exact congrArg jointToOperator (actual X.initial)
  · exact congrArg jointToOperator (sim X.initial)

end SameChannel
end
end OwfCommit.CircuitModel
