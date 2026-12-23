import V19OpeningTerminalRecorded
import V19NPRegisteredOpening

/-! Sum both addressed terminal arms using the original branch weights,
and compare to the selected edge's registered test. -/
namespace OwfCommit.V19OpeningTerminalScore

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol ProverInstruments ProverResponseLaw
open V19SharedOpeningProgram V19NPLocalScoreSum
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message)

local notation "U" => V19NPGenerator.install (uniformFamily R) uniformGenerators

def score {m : ℕ} (s : Fin m) (measure : Bool) (σ : Operator (2^p)) : ℝ :=
  (1/4 : ℝ) * (∑ past : Fin s.val → Bool,
    V19OpeningTerminalCoherent.score A P n p x G j t c s past measure σ) +
  (3/4 : ℝ) * (((edgeOrder G.vertices)[s.val]?).elim 0 fun edge =>
    ∑ pattern ∈ (Finset.univ.filter fun pattern : Fin m → Bool => pattern s = false),
      V19OpeningTerminalRecorded.score A P n p x G j t c edge pattern measure σ)

/-- The weighted addressed score includes the cutoff at padded slots and
the false-edge rule for the recorded arm. It equals the native leaf test
for each external measurement choice. -/
theorem live_score {m : ℕ} (s : Fin m) (measure : Bool) (σ : State (2^p)) :
    score A P n p x G j t c s measure σ.density =
      OpeningMixture.score (V19NPResponseLeaf.liveTest U A P n x G j t (Nat.two_pow_pos p) c s σ) P n measure := by
  let row : Prepared ((U).machines.Memory A n) P n := .live x G j t ⟨2^p,c,σ⟩
  have coherent : (∑ past : Fin s.val → Bool,
      V19OpeningTerminalCoherent.score A P n p x G j t c s past measure σ.density) =
      coherentTotal row s measure σ.density := by
    exact Finset.sum_congr rfl (fun past _ =>
      V19OpeningTerminalCoherent.score_eq A P n p x G j t c σ s past measure σ.density)
  have recorded :
      ((edgeOrder G.vertices)[s.val]?).elim 0 (fun edge =>
        ∑ pattern ∈ (Finset.univ.filter fun pattern : Fin m → Bool => pattern s = false),
          V19OpeningTerminalRecorded.score A P n p x G j t c edge pattern measure σ.density) =
      recordedTotal row s measure σ.density := by
    let pred := fun pattern : Fin m → Bool => pattern s = false
    let F (edge : Edge G.vertices) := ∑ pattern ∈ Finset.univ.filter pred,
      V19OpeningTerminalRecorded.score A P n p x G j t c edge pattern measure σ.density
    let S (edge : Edge G.vertices) := ∑ pattern ∈ Finset.univ.filter pred,
      V19NPLocalOpening.recordedScore row edge pattern measure σ.density
    have scores : F = S := funext fun edge => Finset.sum_congr rfl (fun pattern _ =>
      V19OpeningTerminalRecorded.score_eq A P n p x G j t c σ edge pattern measure σ.density)
    exact congrArg (fun v => ((edgeOrder G.vertices)[s.val]?).elim 0 v) scores
  exact (congrArg₂ (fun a b : ℝ => (1/4 : ℝ) * a + (3/4 : ℝ) * b) coherent recorded).trans
    (V19NPResponseLeaf.liveTest_score U A P n x G j t (Nat.two_pow_pos p) c σ s measure σ).symm

/-- In the common sender register, verification at the selected transcript
has the same score as the physical filters and readout on its row. -/
theorem guarded_score (T : V19NPRowRegister.Register Message)
    {m : ℕ} (s : Fin m) (measure : Bool) (σ : State (2^p))
    (allowed : T.admits ⟨x,G,j,t,c,2^p⟩) (edge : Edge G.vertices)
    (hit : (edgeOrder G.vertices)[s.val]? = some edge) :
    scoreOn (V19NPRegisteredOpening.shared U A P n T m) P n measure
      ((V19NPStreamDensity.guardKernel _ s.val
        (V19NPRegisteredOpening.terminal U A P n T s) x G j t c (2^p)).apply σ.density) =
    score A P n p x G j t c s measure σ.density := by
  rw [V19NPRegisteredOpening.guarded_score U A P n T s measure x G j t c σ allowed edge hit,
    live_score A P n p x G j t c s measure σ]

end
end OwfCommit.V19OpeningTerminalScore
