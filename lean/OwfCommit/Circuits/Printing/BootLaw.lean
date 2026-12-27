import OwfCommit.Circuits.Printing.BootRead

/-!
# Comparing the first measurement with the finite program

The program's measured address and the circuit with no internal
measurement record have isomorphic alphabets. Matching the Born branch
before taking a trace identifies both its mass and its posterior.
-/
namespace OwfCommit.PrintedCircuit.Static.Boot

open ArgumentReduction RelationExecution ClassicalInteraction ProverInstruments Matrix
open SharedOpeningProgram (Hardware)
open CircuitModel (machine Port physical)
open FreshAncilla (Simple bits results)
open CircuitFreshSource (Source)
open CircuitAdaptiveSource.Source (readWord initialLaw initialPost initialJoint
  validSupport mapped_mass)
open SharedOpening (blankState)
open CircuitDefer (blank)
open private OwfCommit.CircuitAdaptiveSource.Source.action_posterior
  from OwfCommit.Circuits.Adaptive.SourceLawPort

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3100

variable (M : Hardware) (n : ℕ)

abbrev Outcome := Fin (2^(start M n).port.env)

def index : Outcome M n ≃ (source M).Outcome n := (call M n).outcome

variable (b : Outcome M n)

theorem label :
    (source M).statement n (index M n b) = readWord (machine M) n (start M n) b := by
  let w := work M n
  change read M n (bits (w := w) (s := 0) (results w 0 ((results w 0).symm
    (b,blank 0))).1 (results w 0 ((results w 0).symm (b,blank 0))).2) = _
  rw [Equiv.apply_symm_apply]
  apply congrArg (read M n)
  funext i
  exact Fin.append_left _ _ i

theorem branch :
    ((start M n).port.measure (C := Unit) (fun _ => none)).branch (blankState 0) b =
      ((source M).measure n).branch (blankState 0) (index M n b) := by
  let S := call M n
  change ((physical S.rawWord).measure (C := Unit) (fun _ => none)).branch (blankState 0) b =
    S.run.branch (blankState 0) (S.outcome b)
  simp only [Action.branch,Port.measure,MeasuredGateError.action,
    Finset.univ_unique,Finset.sum_singleton,Simple.kraus]
  change _ = ∑ _ : Fin 1, S.column b * (blankState 0).density * (S.column b)ᴴ
  rw [Fintype.sum_unique]
  exact congrArg (fun K : Operator (2^data M n) => K * (blankState 0).density * Kᴴ)
    (Simple.raw_kraus S b)

theorem mass :
    initialLaw (start M n) b = (source M).law n (index M n b) := by
  rw [initialLaw,Source.law,SourceStopExecution.Quantum.law_apply,
    SourceStopExecution.Quantum.law_apply]
  exact congrArg (fun K : Operator (2^data M n) => ENNReal.ofReal K.trace.re) (branch M n b)

theorem push :
    (initialLaw (start M n)).map (index M n) = (source M).law n := by
  ext i
  obtain ⟨a,rfl⟩ := (index M n).surjective i
  rw [mapped_mass _ _ (index M n).injective,mass]

theorem posterior :
    initialPost (start M n) b = (source M).posterior n (index M n b) := by
  have ext {d : ℕ} (a b : State d) (same : a.density = b.density) : a = b := by
    cases a; cases b; cases same; rfl
  unfold initialPost Source.posterior
  rw [OwfCommit.CircuitAdaptiveSource.Source.action_posterior,
    OwfCommit.CircuitAdaptiveSource.Source.action_posterior]
  apply ext
  simp only [Action.posterior,Action.weight,branch M n b]

theorem joint :
    initialJoint (machine M) n ((machine M).source n) = (source M).joint n := by
  rw [← start_eq,initialJoint,Source.joint,← push,PMF.map_comp]
  apply congrArg (fun f => (initialLaw (start M n)).map f)
  funext i
  dsimp only [Function.comp_apply]
  rw [label,posterior]

theorem false_iff (R : Relation) :
    (machine M).FalseOnly R ↔ (source M).FalseOnly R := by
  change (∀ n, validSupport (machine M) n ((machine M).source n) R) ↔ _
  simp only [← start_eq]
  constructor
  · intro h n i e
    obtain ⟨j,rfl⟩ := (index M n).surjective i
    rw [label]
    exact h n j (by change initialLaw _ _ ≠ 0; rw [mass]; exact e)
  · intro h n i e
    rw [← label]
    exact h n _ (by change (source M).law _ _ ≠ 0; rw [← mass]; exact e)

end
end OwfCommit.PrintedCircuit.Static.Boot
