import OwfCommit.Circuits.Printing.BootLaw
import OwfCommit.Circuits.Printing.InitialLaw

/-!
# The same initial experiments in both models

The physical matching specifies the new measurement address of every
old outcome, including zero-weight outcomes. The support statement
quantifies over the *whole* measured suffix of the length-only circuit.
-/
namespace OwfCommit.PrintedCircuit.Static.Origin

open ArgumentReduction RelationExecution
open CircuitModel (machine)
open SharedOpeningProgram (Hardware)
open CircuitAdaptiveSource.Source (readWord initialLaw initialPost)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3500

variable (N : Hardware)

theorem physical :
    ∃ C : Copy (Boot.source N), C.Matches ∧ C.origin.experiment = finite N ∧
      (∀ n b, let j := Boot.index N n b
              C.origin.statement n (C.index n j) = readWord (machine N) n (Boot.start N n) b ∧
              C.origin.mass n (C.index n j) = initialLaw (Boot.start N n) b ∧
              C.origin.install.posterior n (C.place n j) = initialPost (Boot.start N n) b) ∧
      (∀ n t, C.origin.mass n t ≠ 0 ↔
        ∃ b ∈ (initialLaw (Boot.start N n)).support, C.index n (Boot.index N n b) = t) := by
  obtain ⟨C,h⟩ := Copy.compile (Boot.source N)
  refine ⟨C,h,funext fun n => ?_,?_,?_⟩
  · exact (C.origin.experiment_eq n).trans ((h.joint n).trans (Boot.joint N n).symm)
  · intro n b j
    exact ⟨(h.label n j).trans (Boot.label N n b),
      (h.weight n j).trans (Boot.mass N n b).symm,
      (h.posterior n j).trans (Boot.posterior N n b).symm⟩
  · intro n t
    rw [h.support]
    constructor
    · rintro ⟨j,u,e⟩
      obtain ⟨b,rfl⟩ := (Boot.index N n).surjective j
      refine ⟨b,?_,e⟩
      change initialLaw _ _ ≠ 0
      rw [Boot.mass]
      exact u
    · rintro ⟨b,u,e⟩
      refine ⟨Boot.index N n b,?_,e⟩
      change (Boot.source N).law _ _ ≠ 0
      rw [← Boot.mass]
      exact u

theorem from_finite :
    ∃ A : Origin, A.data = Boot.data N ∧ A.experiment = finite N ∧
      (∀ R, A.FalseOnly R ↔ (machine N).FalseOnly R) ∧
        ∀ R (a : A.FalseOnly R) (b : (machine N).FalseOnly R) n,
          (A.generate n a).law = ((machine N).generate b n).law := by
  obtain ⟨C,_,e,_⟩ := physical N
  exact ⟨C.origin,rfl,e,promise e,fun _ => samples e⟩

theorem experiments_iff (T : Samples) :
    (∃ M : Hardware, finite M = T) ↔ ∃ A : Origin, A.experiment = T := by
  constructor
  · rintro ⟨M,rfl⟩
    obtain ⟨A,_,e,_⟩ := from_finite M
    exact ⟨A,e⟩
  · rintro ⟨A,rfl⟩
    obtain ⟨M,e⟩ := A.to_finite
    exact ⟨M,e.symm⟩

theorem false_samples_iff (R : Relation) (T : ℕ → PMF (FalseSample R)) :
    (∃ (M : Hardware) (b : (machine M).FalseOnly R),
       (fun n => ((machine M).generate b n).law) = T) ↔
    ∃ (A : Origin) (a : A.FalseOnly R), (fun n => (A.generate n a).law) = T := by
  constructor
  · rintro ⟨M,b,rfl⟩
    obtain ⟨A,_,e,f,_⟩ := from_finite M
    let a := (f R).mpr b
    exact ⟨A,a,funext (samples e a b)⟩
  · rintro ⟨A,a,rfl⟩
    obtain ⟨M,e⟩ := A.to_finite
    let b := (promise e R).mp a
    exact ⟨M,b,(funext (samples e a b)).symm⟩

end
end OwfCommit.PrintedCircuit.Static.Origin
