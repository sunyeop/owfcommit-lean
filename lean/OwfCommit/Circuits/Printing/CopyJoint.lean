import OwfCommit.Circuits.Printing.CopyLaw
import OwfCommit.Circuits.Printing.Sample
import OwfCommit.Circuits.Adaptive.SourceLawInstalled

/-!
# The normalized statement and private workspace as one random variable

The physical output alphabet can be larger. Pushing the original law
through the explicit injection gives exactly the installed law. The
posteriors agree even at null outcomes, because both definitions use
the same convention there. Equality of the workspace law makes no
assumption about the language recognized by the relation.
-/
namespace OwfCommit.PrintedCircuit.Static.Copy

open ArgumentReduction RelationExecution ClassicalInteraction ProverInstruments
open CircuitFreshSource (Source)
open SharedOpening (blankState)
open private OwfCommit.CircuitAdaptiveSource.Source.action_posterior from
  OwfCommit.Circuits.Adaptive.SourceLawPort
open private OwfCommit.CircuitAdaptiveSource.Source.law_inj from
  OwfCommit.Circuits.Adaptive.SourceLawInstalled
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3300

variable {B : Source} (C : Copy B) (n : ℕ)

def place : B.Outcome n ↪ C.origin.install.Outcome n :=
  (C.index n).trans (C.origin.index n).toEmbedding

namespace Matches
variable {C n} (h : C.Matches)

include h

theorem push (n : ℕ) :
    C.origin.install.law n = (B.law n).map (C.place n) := by
  ext j
  obtain ⟨b,rfl⟩ := (C.origin.index n).surjective j
  rw [← C.origin.weight]
  by_cases g : b ∈ Set.range (C.index n)
  · obtain ⟨i,rfl⟩ := g
    rw [h.weight,PMF.map_apply,tsum_eq_single i]
    · exact (ite_eq_left (show C.origin.index n (C.index n i) = C.place n i from rfl)).symm
    · intro j ne
      exact ite_eq_right fun eq => ne ((C.place n).injective eq.symm)
  · rw [h.zero n b g,PMF.map_apply,tsum_fintype]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right fun eq => g ⟨i,(C.origin.index n).injective eq.symm⟩

theorem posterior (n : ℕ) (i : B.Outcome n) :
    C.origin.install.posterior n (C.place n i) = B.posterior n i := by
  have ext {d : ℕ} (a b : State d) (same : a.density = b.density) : a = b := by
    cases a; cases b; cases same; rfl
  have e : (C.origin.install.measure n).branch (blankState 0) (C.place n i) =
      (B.measure n).branch (blankState 0) i :=
    (C.origin.initial n (C.index n i)).symm.trans (h.initial n i)
  unfold Source.posterior
  rw [OwfCommit.CircuitAdaptiveSource.Source.action_posterior,
    OwfCommit.CircuitAdaptiveSource.Source.action_posterior]
  apply ext
  simp only [Action.posterior,Action.weight,e]

theorem joint (n : ℕ) : C.origin.install.joint n = B.joint n := by
  rw [Source.joint,Source.joint,h.push,PMF.map_comp]
  apply congrArg (fun f => (B.law n).map f)
  funext i
  dsimp only [Function.comp_apply]
  rw [h.posterior]
  exact Prod.ext ((C.origin.read n (C.index n i)).trans (h.label n i)) rfl

theorem law {R : Relation} (a : B.FalseOnly R) (b : C.origin.FalseOnly R) (n : ℕ) :
    (C.origin.generate n b).law = (B.generate a n).law := by
  apply OwfCommit.CircuitAdaptiveSource.Source.law_inj
  exact (C.origin.joint n b).trans ((h.joint n).trans (B.generate_joint a n).symm)

end Matches
end
end OwfCommit.PrintedCircuit.Static.Copy
