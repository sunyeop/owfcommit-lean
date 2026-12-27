import OwfCommit.Circuits.Ancillas.SourcePort
import OwfCommit.Circuits.Adaptive.SourceLawInstalled

/-!
# Installation preserves falsity and the full correlated sample

The two preparation types need not have the same output width. We
compare their joint distributions after forgetting the proof component
of each sample, and then use the injectivity of this projection.
-/
namespace OwfCommit.CircuitFreshSource.Source.Installed

open ArgumentReduction RelationExecution
open CircuitModel (Interface)
open CircuitAdaptiveSource (request)
open CircuitAdaptiveSource.Source (readWord validSupport initialJoint interface_joint)
open CircuitDefer (record record_bits)
open FiniteGateSet (basis)
open private OwfCommit.CircuitAdaptiveSource.Source.law_inj from OwfCommit.Circuits.Adaptive.SourceLawInstalled

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

variable {A : Source} {B I : Interface} {R : Relation} (H : A.Installed B I)
include H

theorem read_index (n : ℕ) (i : A.Outcome n) :
    readWord I n (A.prepared n) (A.index n i) = A.statement n i := by
  change I.read n (request n ++ List.ofFn
    ((basis (A.work n + A.records n + 2)).symm (record (A.readout n i)))) = _
  rw [record_bits,← List.append_assoc,H.read]
  rfl

theorem false_iff (R : Relation) : A.FalseOnly R ↔ I.FalseOnly R := by
  change A.FalseOnly R ↔ ∀ n, validSupport I n (I.source n) R
  constructor
  · intro a n
    rw [show I.source n = A.prepared n from H.initial n]
    intro j hj
    obtain ⟨i,hi,rfl⟩ := (A.initial_support_iff n j).mp hj
    rw [H.read_index]
    exact a n i hi
  · intro b n i hi
    have e := b n
    rw [show I.source n = A.prepared n from H.initial n] at e
    have v := e (A.index n i) ((A.initial_support n i).mpr hi)
    rwa [H.read_index] at v

/-- No relation or falsity promise is required for this joint identity. -/
theorem joint_eq (n : ℕ) : initialJoint I n (I.source n) = A.joint n := by
  rw [show I.source n = A.prepared n from H.initial n,initialJoint,A.initial_law,PMF.map_comp]
  apply congrArg (fun f => (A.law n).map f)
  funext i
  simp only [Function.comp_apply,H.read_index,A.initial_posterior]

theorem law (h : A.FalseOnly R) (i : I.FalseOnly R) (n : ℕ) :
    (I.generate i n).law = (A.generate h n).law := by
  apply OwfCommit.CircuitAdaptiveSource.Source.law_inj
  exact (interface_joint i n).trans ((H.joint_eq n).trans (A.generate_joint h n).symm)

end
end OwfCommit.CircuitFreshSource.Source.Installed
