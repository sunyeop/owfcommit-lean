import OwfCommit.Arguments.Provers.PreEdge
import OwfCommit.Arguments.Provers.GraphSuffix
import OwfCommit.Arguments.Provers.OutcomeHistory

/-! The selected edge uses the external receiver. Its chronological send
outcomes select a native preparation for the remaining graph edges. -/
namespace OwfCommit.NPCheckpointOpening

open Matrix ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open GraphInteraction HamiltonianProtocol NativeSenderOpening
open ProverResponseLaw (Prepared)
open NPOpeningAttack NPGraphSuffix
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open private OwfCommit.NPSelectedWire.reportLive from OwfCommit.Arguments.Provers.SelectedWire
open private OwfCommit.NativeSenderOpening.run_finite from OwfCommit.Binding.NativeSenderOpening
open private OwfCommit.NPChallengerWire.tail_unchanged from OwfCommit.Arguments.Provers.ChallengerWire
open private OwfCommit.ProverResponseLaw.action_finite OwfCommit.ProverResponseLaw.commitEdges_finite
  OwfCommit.ProverResponseLaw.support_bind_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (q : NPPreEdge.Checkpoint U D A n)

local notation "C" => NPPreEdge.edgeCircuit U D A P n q
local notation "V" => U.circuits A P n q.statement q.graph q.dim
local notation "Rows" => Option (Commitments q.graph.vertices × (U.Control A n × State q.dim))
local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n

/-- The external interaction retains the original measured send outcomes. -/
def sender : Circuit := NPOutcomeHistory.log C

local notation "Cₗ" => sender U D A P n q

variable (S : OpeningTest)
  (last : Final (Commitments q.graph.vertices) (U.Control A n) q.dim S.dim)

/-- Only the already available classical path chooses the preparation.
The resulting Kraus family acts on the actual post-interaction memory. -/
def finish (t : Transcript) (saved : (Cₗ).Control) : Preparation (Cₗ).memory S.dim :=
  match NPOutcomeHistory.replay C t saved.2 with
  | none => NPAdaptiveFinish.reject _ _
  | some (c,σ) => edges V P n q.repetition last q.remaining (Function.update q.earlier q.edge t) c σ

variable (valid : PublicStop.Rule)

private def rest : Option (Position C P n) → PMF Rows
  | none => PMF.pure none
  | some p => (V).toProver.commitEdges P n q.repetition q.remaining
      (Function.update q.earlier q.edge p.transcript) (p.control,p.state)

/-- The native suffix law before repackaging the conditional memory. -/
def raw : PMF Rows := (run C P n (valid.valid n)).bind (rest U D A P n q)

/-- Repackage a live path with the original graph instance and its private memory. -/
def pack : Rows → Option Prepared₀ := OwfCommit.NPSelectedWire.reportLive U A P n
  q.statement q.graph q.repetition

@[simp] theorem pack_none : pack U D A P n q none = none := rfl

@[simp] theorem pack_some (t : Commitments q.graph.vertices) (c : U.Control A n) (σ : State q.dim) :
    pack U D A P n q (some (t,c,σ)) = some (.live q.statement q.graph q.repetition t ⟨q.dim,c,σ⟩) := rfl

theorem resume_eq_map :
    NPPreEdge.resume U D A P n valid (some q) =
      (raw U D A P n q valid).map (pack U D A P n q) := rfl

private theorem rest_finite (o : Option (Position C P n)) :
    (rest U D A P n q o).support.Finite := by
  rcases o with _ | p
  · simp [rest, PMF.support_pure]
  · apply OwfCommit.ProverResponseLaw.commitEdges_finite
    intro j e earlier t s
    exact OwfCommit.ProverResponseLaw.action_finite ((V).send j e earlier t s.1) s.2

private theorem raw_finite : (raw U D A P n q valid).support.Finite :=
  OwfCommit.ProverResponseLaw.support_bind_finite _ _
    (OwfCommit.NativeSenderOpening.run_finite C P n (valid.valid n) (P.rounds n))
    (fun o => rest_finite U D A P n q o)

private theorem mean_congr {X : Type} {z : ℕ} (μ : PMF X) (f g : X → Operator z)
    (h : ∀ x ∈ μ.support, f x = g x) : NPPathMean.mean μ f = NPPathMean.mean μ g := by
  apply tsum_congr
  intro x
  by_cases mem : x ∈ μ.support
  · rw [h x mem]
  · have zero : μ x = 0 := not_ne_iff.mp (fun ne => mem ((PMF.mem_support_iff μ x).mpr ne))
    simp [zero]

private theorem preparedDensity_mean (F : Transcript → (Cₗ).Control → Preparation (Cₗ).memory S.dim) :
    preparedDensity Cₗ S F P n (valid.valid n) = NPPathMean.mean (run Cₗ P n (valid.valid n))
      (branchDensity Cₗ S F P n) := by
  rw [NPPathMean.enumerated _ (index Cₗ P n (valid.valid n))]
  rfl

/-- The prepared density is the expectation of the terminal Kraus
operation on every live native posterior. Early aborts carry zero mass. -/
theorem preparedDensity_eq_raw :
    preparedDensity Cₗ S (finish U D A P n q S last) P n (valid.valid n) =
      NPPathMean.mean (raw U D A P n q valid) (value last) := by
  have forgetLaw : (run Cₗ P n (valid.valid n)).map (Option.map (NPOutcomeHistory.forget C P n)) =
      run C P n (valid.valid n) := NPOutcomeHistory.run_forget C P n (valid.valid n) (P.rounds n)
  rw [preparedDensity_mean, raw, ← forgetLaw, PMF.bind_map, NPPathMean.bind]
  · apply mean_congr
    intro o mem
    rcases o with _ | p
    · rw [Function.comp_apply, Option.map_none, rest, NPPathMean.pure]
      rfl
    · have replay := NPOutcomeHistory.replay_of_support C P n (valid.valid n) (P.rounds n) p mem
      change (finish U D A P n q S last p.transcript p.control).apply p.state.density = _
      unfold finish
      rw [replay]
      exact edges_law V P n q.repetition last q.remaining
        (Function.update q.earlier q.edge p.transcript) p.control.1 p.state
  · exact OwfCommit.NativeSenderOpening.run_finite Cₗ P n (valid.valid n) (P.rounds n)
  · exact fun o _ => rest_finite U D A P n q (Option.map (NPOutcomeHistory.forget C P n) o)

/-- Use a payoff on the original live prepared values. The agreement
hypothesis is needed only on terminal rows reached from this checkpoint. -/
theorem preparedDensity_eq_resume (payoff : Option Prepared₀ → Operator S.dim)
    (agrees : ∀ row ∈ (raw U D A P n q valid).support,
      payoff (pack U D A P n q row) = value last row) :
    preparedDensity Cₗ S (finish U D A P n q S last) P n (valid.valid n) =
      NPPathMean.mean (NPPreEdge.resume U D A P n valid (some q)) payoff := by
  rw [preparedDensity_eq_raw, resume_eq_map, NPPathMean.map _ _ _ (raw_finite U D A P n q valid)]
  exact mean_congr _ _ _ (fun row h => (agrees row h).symm)

/-- Keep the opening labels for the selected edge's final transcript. -/
def guardTerminal : Final (Commitments q.graph.vertices) (U.Control A n) q.dim S.dim :=
  fun t c σ => (last t c σ).restrict (fun i => S.transcript i = t q.edge)

/-- Subsequent commitments leave the previously reached selected-edge
transcript intact, so the terminal guard enforces external transcript support. -/
theorem branch_support (outside : q.edge ∉ q.remaining) (p : Position Cₗ P n)
    (mem : some p ∈ (run Cₗ P n (valid.valid n)).support) (i j : Fin S.dim)
    (off : S.transcript i ≠ p.transcript ∨ S.transcript j ≠ p.transcript) :
    branchDensity Cₗ S (finish U D A P n q S (guardTerminal U D A n q S last)) P n (some p) i j = 0 := by
  let L := guardTerminal U D A n q S last
  let earlier := Function.update q.earlier q.edge p.transcript
  let μ := (V).toProver.commitEdges P n q.repetition q.remaining earlier (p.control.1,p.state)
  have replay := NPOutcomeHistory.replay_of_support C P n (valid.valid n) (P.rounds n) p mem
  change (finish U D A P n q S L p.transcript p.control).apply p.state.density i j = 0
  unfold finish
  rw [replay, edges_law]
  change NPPathMean.mean μ (value L) i j = 0
  have finite : μ.support.Finite := rest_finite U D A P n q (some (NPOutcomeHistory.forget C P n p))
  rw [NPPathMean.on_set μ _ finite.toFinset (fun _ h => finite.mem_toFinset.mpr h), Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro row included
  rcases row with _ | ⟨t,c,σ⟩
  · simp [value]
  · have atEdge : t q.edge = p.transcript := by
      have stays := OwfCommit.NPChallengerWire.tail_unchanged P n q.repetition q.edge (V).toProver
        q.remaining earlier (p.control.1,p.state) outside (finite.mem_toFinset.mp included)
      simpa [earlier] using stays
    change (((μ (some (t,c,σ))).toReal) • ((last t c σ).restrict
      (fun a => S.transcript a = t q.edge)).apply σ.density) i j = 0
    rw [Matrix.smul_apply, Preparation.restrict_entry, atEdge,
      ite_eq_right (fun h => off.elim (fun h' => h' h.1) (fun h' => h' h.2)), smul_zero]

/-- The external transcript guard has no further effect after the terminal
preparations have been projected onto their actual selected transcript. -/
theorem preparedDensity_restrict_eq (outside : q.edge ∉ q.remaining) :
    let F := finish U D A P n q S (guardTerminal U D A n q S last)
    preparedDensity Cₗ S (restrictToTranscript Cₗ S F) P n (valid.valid n) =
      preparedDensity Cₗ S F P n (valid.valid n) := by
  dsimp only
  rw [preparedDensity_mean, preparedDensity_mean]
  apply mean_congr
  intro o mem
  rcases o with _ | p
  · rfl
  · ext i j : 1
    change ((finish U D A P n q S (guardTerminal U D A n q S last) p.transcript p.control).restrict
      (fun a => S.transcript a = p.transcript)).apply p.state.density i j = _
    rw [Preparation.restrict_entry]
    by_cases hi : S.transcript i = p.transcript
    · by_cases hj : S.transcript j = p.transcript
      · rw [ite_eq_left ⟨hi,hj⟩]
        rfl
      · rw [ite_eq_right (fun h => hj h.2)]
        exact (branch_support U D A P n q S last valid outside p mem i j (Or.inr hj)).symm
    · rw [ite_eq_right (fun h => hi h.1)]
      exact (branch_support U D A P n q S last valid outside p mem i j (Or.inl hi)).symm

/-- The physically guarded opening has the native suffix density with
each terminal preparation projected onto its selected transcript. -/
theorem guardedPreparedDensity_eq_resume (outside : q.edge ∉ q.remaining)
    (payoff : Option Prepared₀ → Operator S.dim)
    (agrees : ∀ row ∈ (raw U D A P n q valid).support,
      payoff (pack U D A P n q row) = value (guardTerminal U D A n q S last) row) :
    let F := finish U D A P n q S (guardTerminal U D A n q S last)
    preparedDensity Cₗ S (restrictToTranscript Cₗ S F) P n (valid.valid n) =
      NPPathMean.mean (NPPreEdge.resume U D A P n valid (some q)) payoff := by
  dsimp only
  rw [preparedDensity_restrict_eq U D A P n q S last valid outside]
  exact preparedDensity_eq_resume U D A P n q S _ valid payoff agrees

end
end OwfCommit.NPCheckpointOpening
