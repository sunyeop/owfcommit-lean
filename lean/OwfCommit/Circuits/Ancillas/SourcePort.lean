import OwfCommit.Circuits.Ancillas.SourceNative
import OwfCommit.Circuits.Ancillas.Law
import OwfCommit.Circuits.Adaptive.SourceLawPort

/-!
# Terminal work outcomes and histories in the installed source

The compiled port uses two extra clean bits. Its supported outcomes are
in bijection with the supported outcomes of the original source, with
the same probabilities and normalized conditional private states.
-/
namespace OwfCommit.CircuitFreshSource.Source

open FreshAncilla (port address address_injective)
open CircuitAdaptiveSource.Source (initialLaw initialPost mapped_mass)
open CircuitModel (Preparation)
open SharedOpening (blankState)
open private OwfCommit.CircuitAdaptiveSource.Source.action_law
  OwfCommit.CircuitAdaptiveSource.Source.action_posterior from OwfCommit.Circuits.Adaptive.SourceLawPort

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600

variable (A : Source) (n : ℕ)

def prepared : Preparation := ⟨A.data n,port (A.operations n)⟩

def index : A.Outcome n → Fin (2^(A.work n + A.records n + 2)) :=
  address (A.work n) (A.records n)

theorem index_injective : Function.Injective (A.index n) := address_injective _ _

theorem initial_law : initialLaw (A.prepared n) = (A.law n).map (A.index n) := by
  unfold initialLaw law
  rw [OwfCommit.CircuitAdaptiveSource.Source.action_law,
    OwfCommit.CircuitAdaptiveSource.Source.action_law]
  exact FreshAncilla.outcome_law (A.operations n) (A.valid n)
    (fun _ => none) (fun _ => none) (blankState 0)

theorem initial_mass (i : A.Outcome n) :
    initialLaw (A.prepared n) (A.index n i) = A.law n i := by
  rw [A.initial_law]
  exact mapped_mass _ _ (A.index_injective n) _

theorem initial_support (i : A.Outcome n) :
    A.index n i ∈ (initialLaw (A.prepared n)).support ↔ i ∈ (A.law n).support := by
  change initialLaw (A.prepared n) (A.index n i) ≠ 0 ↔ A.law n i ≠ 0
  rw [A.initial_mass]

theorem initial_support_iff (j : Fin (2^(A.work n + A.records n + 2))) :
    j ∈ (initialLaw (A.prepared n)).support ↔
      ∃ i ∈ (A.law n).support, A.index n i = j := by
  rw [A.initial_law,PMF.mem_support_map_iff]

theorem initial_posterior (i : A.Outcome n) :
    initialPost (A.prepared n) (A.index n i) = A.posterior n i := by
  unfold initialPost posterior
  rw [OwfCommit.CircuitAdaptiveSource.Source.action_posterior,
    OwfCommit.CircuitAdaptiveSource.Source.action_posterior]
  exact FreshAncilla.posterior (A.operations n) (A.valid n)
    (fun _ => none) (fun _ => none) (blankState 0) i

end
end OwfCommit.CircuitFreshSource.Source
