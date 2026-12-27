import OwfCommit.Circuits.Adaptive.SourceLawNative

/-!
# The deferred initial measurement

Here an arbitrary preparation, independent of the surrounding interface,
can be replaced by the compiled source. Its outcome space has two extra
bits. Both are zero on the support. Removing them preserves the mass of
each individual history and the full normalized state on that history.
-/
namespace OwfCommit.CircuitAdaptiveSource.Source

open ArgumentReduction RelationExecution ProverInstruments SourceStopExecution
open SharedOpening (blankState)
open CircuitDefer (port suffix suffix_injective)
open CircuitModel (Preparation)
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

variable {C : Type} {d : ℕ}

private theorem action_law (S : Action C d) (ρ : State d) :
    Quantum.law S.instrument ρ = S.outcomeLaw ρ := by
  ext i
  rw [Quantum.law_apply,Action.outcomeLaw,PMF.ofFintype_apply]
  rfl

open private OwfCommit.SourceStopExecution.Quantum.enumeration
  OwfCommit.SourceStopExecution.Quantum.action from OwfCommit.Recording.SourceStopExecution

private theorem action_posterior (S : Action C d) (ρ : State d) (i : Fin S.outcomes) :
    Quantum.posterior S.instrument ρ i = S.posterior ρ i := by
  have eq (s t : State d) (e : s.density = t.density) : s = t := by
    cases s; cases t; cases e; rfl
  have branch : (OwfCommit.SourceStopExecution.Quantum.action S.instrument).branch ρ
      (OwfCommit.SourceStopExecution.Quantum.enumeration i) = S.branch ρ i := by
    change S.branch ρ ((OwfCommit.SourceStopExecution.Quantum.enumeration
      (O := Fin S.outcomes)).symm (OwfCommit.SourceStopExecution.Quantum.enumeration i)) = _
    rw [Equiv.symm_apply_apply]
  apply eq
  simp only [Quantum.posterior,Action.posterior,Action.weight,branch]

theorem mapped_mass {X Y : Type} (μ : PMF X) (f : X → Y) (inj : Function.Injective f)
    (i : X) : μ.map f (f i) = μ i := by
  rw [PMF.map_apply,tsum_eq_single i]
  · simp
  · intro j ne
    simp [inj.eq_iff,ne.symm]

def initialLaw (p : Preparation) : PMF (Fin (2^p.port.env)) :=
  Quantum.law (p.port.measure (C := Unit) (fun _ => none)).instrument (blankState 0)

def initialPost (p : Preparation) (i : Fin (2^p.port.env)) : State (2^p.bits) :=
  Quantum.posterior (p.port.measure (C := Unit) (fun _ => none)).instrument (blankState 0) i

variable (A : Source) (n : ℕ)

def prepared : Preparation := ⟨A.data n,port (A.operations n)⟩

theorem initial_law : initialLaw (A.prepared n) = (A.law n).map suffix := by
  unfold initialLaw law
  rw [action_law,action_law]
  exact CircuitDefer.outcome_law (C := Unit) (A.operations n) (A.valid n)
    (fun _ => none) (fun _ => none) (blankState 0)

theorem initial_mass (i : Fin (2^A.records n)) :
    initialLaw (A.prepared n) (suffix i) = A.law n i := by
  rw [A.initial_law]
  exact mapped_mass _ _ (suffix_injective _) _

theorem initial_support (i : Fin (2^A.records n)) :
    suffix i ∈ (initialLaw (A.prepared n)).support ↔ i ∈ (A.law n).support := by
  change initialLaw (A.prepared n) (suffix i) ≠ 0 ↔ A.law n i ≠ 0
  rw [A.initial_mass]

theorem initial_support_iff (j : Fin (2^(A.records n+2))) :
    j ∈ (initialLaw (A.prepared n)).support ↔
      ∃ i ∈ (A.law n).support, suffix i = j := by
  rw [A.initial_law,PMF.mem_support_map_iff]

theorem initial_posterior (i : Fin (2^A.records n)) :
    initialPost (A.prepared n) (suffix i) = A.posterior n i := by
  unfold initialPost posterior
  rw [action_posterior,action_posterior]
  exact CircuitDefer.posterior (C := Unit) (A.operations n) (A.valid n)
    (fun _ => none) (fun _ => none) (blankState 0) i

end
end OwfCommit.CircuitAdaptiveSource.Source
