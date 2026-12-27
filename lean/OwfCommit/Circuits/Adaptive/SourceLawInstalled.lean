import OwfCommit.Circuits.Adaptive.SourceLawPort

/-!
# Falsity and correlated memory survive installation

The two output caps and path types need not coincide. Equality of the
joint law is proved after forgetting the proofs of falsity, then lifted
back by injectivity.
-/
namespace OwfCommit.CircuitAdaptiveSource.Source

open ArgumentReduction RelationExecution
open CircuitDefer (suffix record record_bits)
open CircuitModel (Preparation Interface)
open FiniteGateSet (basis)
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

def readWord (I : Interface) (n : ℕ) (p : Preparation) (i : Fin (2^p.port.env)) : Message :=
  I.read n (request n ++ List.ofFn ((basis p.port.env).symm i))

def validSupport (I : Interface) (n : ℕ) (p : Preparation) (R : Relation) : Prop :=
  ∀ i ∈ (initialLaw p).support, ¬ HasWitness R (readWord I n p i)

def initialJoint (I : Interface) (n : ℕ) (p : Preparation) : PMF (Message × Workspace) :=
  (initialLaw p).map fun i => (readWord I n p i,workspace (initialPost p i))

variable {A : Source} {I B : Interface} {R : Relation}

private theorem sample_inj :
    Function.Injective (fun x : FalseSample R => (x.statement,x.prover)) := by
  rintro ⟨x,h,s⟩ ⟨y,k,t⟩ E
  change (x,s) = (y,t) at E
  cases E
  rfl

private theorem law_inj :
    Function.Injective (fun μ : PMF (FalseSample R) => μ.map fun x => (x.statement,x.prover)) := by
  intro μ ν e
  let f := fun x : FalseSample R => (x.statement,x.prover)
  change μ.map f = ν.map f at e
  ext x
  rw [← mapped_mass μ f sample_inj x,← mapped_mass ν f sample_inj x,e]

theorem interface_joint (i : I.FalseOnly R) (n : ℕ) :
    ((I.generate i n).law.map fun x => (x.statement,x.prover)) =
      initialJoint I n (I.source n) := by
  rw [joint_law]
  apply congrArg (fun f => (initialLaw (I.source n)).map f)
  funext j
  exact Prod.ext (I.report_eq n j) rfl

namespace Installed

variable (H : A.Installed B I)
include H

theorem read_suffix (n : ℕ) (i : Fin (2^A.records n)) :
    readWord I n (A.prepared n) (suffix i) = A.statement n i := by
  change I.read n (request n ++ List.ofFn ((basis (A.records n+2)).symm
    (record ((basis (A.records n)).symm i)))) = _
  rw [record_bits,← List.append_assoc,H.read]
  rfl

theorem false_iff (R : Relation) : A.FalseOnly R ↔ I.FalseOnly R := by
  change (∀ n, ∀ i ∈ (A.law n).support, ¬ HasWitness R (A.statement n i)) ↔
    (∀ n, validSupport I n (I.source n) R)
  constructor
  · intro a n
    rw [show I.source n = A.prepared n from H.initial n]
    intro j hj
    obtain ⟨i,hi,rfl⟩ := (A.initial_support_iff n j).mp hj
    rw [H.read_suffix]
    exact a n i hi
  · intro b n i hi
    have e := b n
    rw [show I.source n = A.prepared n from H.initial n] at e
    have v := e (suffix i) ((A.initial_support n i).mpr hi)
    rwa [H.read_suffix] at v

/-- This also identifies the joint distribution for unrestricted sources,
before imposing falsity for a particular relation. -/
theorem joint_eq (n : ℕ) : initialJoint I n (I.source n) = A.joint n := by
  rw [show I.source n = A.prepared n from H.initial n,initialJoint,A.initial_law,PMF.map_comp]
  apply congrArg (fun f => (A.law n).map f)
  funext i
  simp only [Function.comp_apply,H.read_suffix,A.initial_posterior]

theorem law (h : A.FalseOnly R) (i : I.FalseOnly R) (n : ℕ) :
    (I.generate i n).law = (A.generate h n).law := by
  apply law_inj
  exact (interface_joint i n).trans ((H.joint_eq n).trans (A.generate_joint h n).symm)

end Installed
end
end OwfCommit.CircuitAdaptiveSource.Source
