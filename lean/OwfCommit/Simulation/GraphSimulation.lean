import OwfCommit.Simulation.MatrixGuess
import OwfCommit.Simulation.VerifierSimulation
import OwfCommit.Model.ProtocolCost

/-!
# Round circuits for the graph simulator

For each final test, the hybrid argument replaces one round at a time by its simulation.
Padding the list of edge changes to a common length gives uniform estimates for true graphs
within a polynomial vertex bound.
-/
namespace OwfCommit.GraphSimulation

open Filter HamiltonianProtocol VerifierSimulation SequentialSoundness MatchedSimulation SimulationBounds
open scoped ENNReal InnerProductSpace ComplexOrder
noncomputable section

/-- Extend an edge list to a common polynomial bound. Past the last
    actual edge the two hybrids are identical. -/
private def padHybrids {P n m a b} (H : MatrixHybrids P n m a b) {M : ℕ}
    (hm : 0 < m) (hb : m ≤ M) : MatrixHybrids P n M a b where
  value j := H.value (min j m)
  first := by simpa using H.first
  last := by simpa [min_eq_right hb] using H.last
  switch j _ := by
    by_cases hj : j < m
    · simpa only [min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj)] using H.switch j hj
    · obtain ⟨C,_⟩ := H.switch 0 hm
      have hle : m ≤ j := le_of_not_gt hj
      exact ⟨C,by simp [min_eq_right hle,min_eq_right (hle.trans (Nat.le_succ j))]⟩

private def padGuess {P n m a b η} (G : Guess P n m a b η) {M : ℕ}
    (hm : 0 < m) (hb : m ≤ M) : Guess P n M a b η where
  zeroBranch := G.zeroBranch
  honestCycle := G.honestCycle
  simulatedCycle := G.simulatedCycle
  reference := G.reference
  sampling := G.sampling
  hybrids := padHybrids G.hybrids hm hb

/-- Each matched test runs the matrix experiment on the given public
    graph and the translated witness. Padded private dimension may vary
    with the verifier, test and hybrid. -/
structure Evaluation (P : BitProtocol) (n : ℕ) (X : TrueInput) where
  privateDim : ℕ
  refDim : ℕ
  game : MatrixGuess.Game P n X.vertices privateDim refDim
  graph_eq : game.graph = X.graph
  witness_eq : orderedCycle game.order = X.witness
  N : ℕ
  pos : NeZero N
  decode : Fin N ≃ Relabeling X.vertices
  fallback : Relabeling X.vertices

def Evaluation.matched {P n X} (L : Evaluation P n X) : ℝ := L.game.matched L.decode L.fallback

def Evaluation.guess {P n X} (L : Evaluation P n X) {cap : ℕ}
    (hm : 0 < MatrixGuess.entries X.vertices) (hc : MatrixGuess.entries X.vertices ≤ cap) :
    Guess P n cap (2 * L.matched) L.game.real (MatrixGuess.samplerError n) := by
  letI := L.pos
  exact padGuess (L.game.toGuess L.decode L.fallback) hm hc

/-- Gate-level identifications for one round. The sampling error and the
    change in a tested probability under an edge switch are proved from
    the matrix experiments in the fields below. -/
structure RoundCircuit (P : BitProtocol) (n : ℕ) (X : TrueInput) (a b : ℝ) where
  aux : ℕ
  work : ℕ
  J : OpeningSpace aux →ₗᵢ[ℂ] OpeningSpace work
  test : OpeningSpace work →L[ℂ] OpeningSpace work
  projective : IsStarProjection test
  x : OpeningSpace aux
  unit : ‖x‖ = 1
  F : OpeningSpace work →L[ℂ] OpeningSpace work
  contraction : ‖F‖ ≤ 1
  balance : ∀ y : OpeningSpace aux, ‖y‖ = 1 → ∃ L : Evaluation P n X,
    L.matched = ‖test (J y)‖^2 ∧ L.game.real = 1
  response : Evaluation P n X
  matchScore : response.matched = (⟪test (J x),F (test (J x))⟫_ℂ).re
  realScore : response.game.real = a
  output : b = (⟪QuantumRewinding.oneRewind J test x,F (QuantumRewinding.oneRewind J test x)⟫_ℂ).re

def RoundCircuit.toRound {P n X a b cap} (U : RoundCircuit P n X a b)
    (hm : 0 < MatrixGuess.entries X.vertices) (hc : MatrixGuess.entries X.vertices ≤ cap) :
    Round P n cap a b (MatrixGuess.samplerError n) where
  aux := U.aux
  work := U.work
  J := U.J
  test := U.test
  projective := U.projective
  x := U.x
  unit := U.unit
  F := U.F
  contraction := U.contraction
  balance y hy := by
    obtain ⟨L,h,r⟩ := U.balance y hy
    simpa only [← h, ← r] using (show Nonempty _ from ⟨L.guess hm hc⟩)
  response := by
    simpa only [U.matchScore,U.realScore] using U.response.guess hm hc
  output := U.output

structure Simulation (V : ViewModel) (P : BitProtocol) where
  compile : V.Verifier → V.Simulator
  gates : ∀ A n (X : TrueInput), let v := V.views P A (compile A) n X
    ∀ T : Operator v.dim, T.PosSemidef → (1-T).PosSemidef →
      ∃ s : ℕ → ℝ, v.effectGap T = s 0 - s (logSquaredRounds n) ∧
        ∀ j < logSquaredRounds n, Nonempty (RoundCircuit P n X (s j) (s (j+1)))

private theorem edges_pos (X : TrueInput) : 0 < MatrixGuess.entries X.vertices := by
  rw [MatrixGuess.entries,ProtocolCost.edgeOrder_length,ProtocolCost.card_edges]
  exact Nat.choose_pos (by have := X.validCycle.1; omega)

def Simulation.toRealization {V P} (L : Simulation V P) : SimulatorRealization V P where
  compile := L.compile
  certificates A C l := by
    let cap (n : ℕ) := (C * (n+1)^l)^2
    refine ⟨cap,MatrixGuess.samplerError,2*(l+1),?_, MatrixGuess.samplerError_nonneg,
      MatrixGuess.samplerError_negligible,Eventually.of_forall ?_⟩
    · filter_upwards [eventually_ge_atTop C] with n hn
      calc
        cap n ≤ ((n+1)*(n+1)^l)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = _ := by rw [mul_comm (n+1),← pow_succ,← pow_mul,Nat.mul_comm (l+1)]
    · intro n X hX
      have hc : MatrixGuess.entries X.vertices ≤ cap n :=
        (ProtocolCost.edgeOrder_length _).le.trans ((ProtocolCost.card_edges_le _).trans
          (Nat.pow_le_pow_left hX 2))
      exact ⟨⟨fun T hT hC => by
        obtain ⟨s,hs,hj⟩ := L.gates A n X T hT hC
        exact ⟨s,hs,fun j jlt => (hj j jlt).map (fun U => U.toRound (edges_pos X) hc)⟩⟩⟩

end
end OwfCommit.GraphSimulation
