import OwfCommit.Circuits.Participants.Prover
import OwfCommit.Arguments.Provers.StreamSource

/-!
# Replacing measured moves after a correlated false-instance source

Every successful move keeps the dimension chosen by the generator.
Thus equality of the reported message, control and posterior-state laws
is needed only at that dimension. The actual circuits may have different
outcome spaces. The comparison keeps abort and the whole surviving
memory at every prefix of the repeated interaction.
-/
namespace OwfCommit.CircuitAdaptiveGraph

open ArgumentReduction RelationExecution ProverInstruments GraphInteraction
open CircuitModel (Strategy family falseExperiment)
open SequentialSoundness (logSquaredRounds)
open private OwfCommit.NPStreamSource.prefix_packed from OwfCommit.Arguments.Provers.StreamSource

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000
set_option maxRecDepth 2500

variable {K : ReductionModel} {R : Relation}
    (D : WitnessPreservingReduction K R) (P : BitProtocol) (A B : Strategy R)

abbrev Memory := (d : ℕ) × (Message × State d)

def paths (n : ℕ) (s : FalseSample R) (k : ℕ) : PMF (Option Memory) :=
  (((family (fun _ : Unit => A)).machines.sampleRun D WireSoundness.verifier
    () P n s).run k)

private theorem fixed (n : ℕ) (s : FalseSample R) (k : ℕ) :
    let G := D.target n s.statement
    let ρ : State s.prover.dim := ⟨s.prover.density,s.prover.positive,s.prover.normalized⟩
    paths D P A n s k =
      (((A.moves P n s.statement G s.prover.dim).toProver.process P n
        (WireSoundness.verifier P n G) (PMF.pure (A.start n s.statement G,ρ))).run k).map
          (Option.map (fun z => (⟨s.prover.dim,z⟩ : Memory))) :=
  OwfCommit.NPStreamSource.prefix_packed (family (fun _ : Unit => A)) D () P n s k

theorem paths_eq (n : ℕ) (s : FalseSample R) (k : ℕ)
    (st : A.start n s.statement (D.target n s.statement) =
      B.start n s.statement (D.target n s.statement))
    (moves : (A.moves P n s.statement (D.target n s.statement) s.prover.dim).toProver =
      (B.moves P n s.statement (D.target n s.statement) s.prover.dim).toProver) :
    paths D P A n s k = paths D P B n s k := by
  rw [fixed,fixed,st,moves]

private theorem mixture (n : ℕ) :
    falseExperiment D P A n =
      (A.generate n).bind fun s => (paths D P A n s (logSquaredRounds n)).map Option.isSome := rfl

/-- The support condition does not quantify over fictitious initial
states or statements with zero probability. -/
theorem experiment_of_paths (gen : A.generate = B.generate)
    (eq : ∀ n, ∀ y ∈ (A.generate n).support, ∀ k, paths D P A n y k = paths D P B n y k) :
    falseExperiment D P A = falseExperiment D P B := by
  funext n
  rw [mixture,mixture,← gen,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (A.generate n))
  funext y h
  rw [eq n y h]

/-- Conversion to a classical-message prover uses just the run law of
each action, including its conditioned quantum state. -/
theorem moves_eq {h d : ℕ} (S T : Circuits Message h d)
    (send : ∀ j e earlier t c ρ,
      (S.send j e earlier t c).run ρ = (T.send j e earlier t c).run ρ)
    (answer : ∀ j t b c ρ, (S.answer j t b c).run ρ = (T.answer j t b c).run ρ) :
    S.toProver = T.toProver := by
  unfold Circuits.toProver
  congr 1
  · funext j e earlier t z
    exact send j e earlier t z.1 z.2
  · funext j t b z
    exact answer j t b z.1 z.2

theorem congr (data : ℕ → ℕ) (gen : A.generate = B.generate) (start : A.start = B.start)
    (dim : ∀ n, ∀ y ∈ (A.generate n).support, y.prover.dim = 2^data n)
    (send : ∀ n x G j e earlier t c ρ,
      ((A.moves P n x G (2^data n)).send j e earlier t c).run ρ =
        ((B.moves P n x G (2^data n)).send j e earlier t c).run ρ)
    (answer : ∀ n x G j t b c ρ,
      ((A.moves P n x G (2^data n)).answer j t b c).run ρ =
        ((B.moves P n x G (2^data n)).answer j t b c).run ρ) :
    falseExperiment D P A = falseExperiment D P B := by
  apply experiment_of_paths D P A B gen
  intro n y hy k
  apply paths_eq
  · rw [start]
  · rw [dim n y hy]
    exact moves_eq _ _ (send n _ _) (answer n _ _)

end
end OwfCommit.CircuitAdaptiveGraph
