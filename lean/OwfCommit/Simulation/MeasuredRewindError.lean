import OwfCommit.Simulation.MeasuredSimulator

/-! Stability of the physical rewind under an error in the measured successful
branch. The two circuits can use different environments and different unitaries. -/
namespace OwfCommit.MeasuredRewindError

open ClassicalInteraction Matrix RewindCircuit QuantumRewinding RepeatedChannels
open VerifiedSimulation SZKApproximateRepeats VerifierSimulation
open scoped Classical ENNReal InnerProductSpace ComplexOrder
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 650000

/-- Distinguishing advantage for the subnormalized successful output, including
arbitrary entangled references. Testing the identity also bounds its probability. -/
def MatchedGap {d : ℕ} (C D : Circuit d) (ε : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ T : Operator (d*r)), ρ.PosSemidef → ρ.trace = 1 →
    T.PosSemidef → (1-T).PosSemidef →
    |(T * C.matchedOutput ρ).trace.re - (T * D.matchedOutput ρ).trace.re| ≤ ε

def Balanced {d : ℕ} (C : Circuit d) (δ : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : Operator (d*r)), ρ.PosSemidef → ρ.trace = 1 →
    |C.matchProbability ρ - 1/2| ≤ δ

variable {d : ℕ} {C D : Circuit d} {ε δ : ℝ}

theorem Balanced.transfer (h : Balanced C δ) (gap : MatchedGap C D ε) : Balanced D (δ+ε) := by
  intro r ρ pos tr
  have p := gap r ρ 1 pos tr Matrix.PosSemidef.one (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  simp only [Matrix.one_mul,Circuit.matchedOutput_trace_re] at p
  exact (abs_sub_le _ (C.matchProbability ρ) _).trans (by
    rw [abs_sub_comm (D.matchProbability ρ)]
    linarith only [p,h r ρ pos tr])

theorem rewind_score (h : Balanced C δ) (hδ : 0 ≤ δ) {r : ℕ}
    (ρ T : Operator (d*r)) (pos : ρ.PosSemidef) (tr : ρ.trace = 1)
    (ht : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(T * (C.referenceChannel r).apply ρ).trace.re - 2*(T * C.matchedOutput ρ).trace.re| ≤ 6*δ := by
  let p := d*r
  have bound := compressedEffect_error_le (C.J r p) (C.P_projective r p) hδ (fun y unit => by
    rw [← C.matchProbability_pure r p]
    apply h _ _ (densityOf_pos y)
    rw [densityOf_trace,unit]
    norm_num)
  rw [C.purifiedBorn ρ T pos,C.matchedBorn ρ T pos]
  exact abs_oneRewind_test_sub_matched_le _ (C.P_projective r p) bound _
    (C.effect_contract p T ht hc) (purify_norm ρ pos tr)

theorem roundGap (h : Balanced C δ) (gap : MatchedGap C D ε) (hδ : 0 ≤ δ) (he : 0 ≤ ε) :
    RoundGap C.instrument D.instrument (12*δ + 8*ε) := by
  intro r ρ T pos tr ht hc
  have a := rewind_score h hδ ρ T pos tr ht hc
  have b := rewind_score (h.transfer gap) (add_nonneg hδ he) ρ T pos tr ht hc
  have ab := gap r ρ T pos tr ht hc
  change |(T * (C.referenceChannel r).apply ρ).trace.re - (T * (D.referenceChannel r).apply ρ).trace.re| ≤ _
  obtain ⟨al,au⟩ := abs_le.mp a
  obtain ⟨bl,bu⟩ := abs_le.mp b
  obtain ⟨l,u⟩ := abs_le.mp ab
  exact abs_le.mpr ⟨by linarith only [al,bu,l],by linarith only [au,bl,u]⟩

open private OwfCommit.VerifiedSimulation.RoundRealization.balanceEq
  OwfCommit.VerifiedSimulation.RoundRealization.contains from OwfCommit.Simulation.VerifiedSimulation
open private OwfCommit.GraphSimulation.edges_pos from OwfCommit.Simulation.GraphSimulation

/-- The input-independent balance bound for the ideal circuit follows from
statistical hiding on the true graph. This includes every reference dimension. -/
theorem native_balance (A : NativePrograms) (P : BitProtocol) (V : A.Verifier)
    (n : ℕ) (X : TrueInput) (i : Fin (SequentialSoundness.logSquaredRounds n)) {η : ℝ}
    (nonneg : 0 ≤ η) (hide : ∀ R, (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal η) :
    Balanced (A.canonicalDilation.round V P n X.vertices X.graph X.privateDim i)
      (((MatrixGuess.entries X.vertices : ℝ)*η + MatrixGuess.samplerError n)/2) := by
  intro r ρ pos tr
  let Q := asDensity ρ pos tr
  let Y : TrueInput := { X with
    referenceDim := r
    initial := Q.matrix
    initial_pos := Q.positive
    initial_trace := Q.normalized }
  let D := (A.implementationWith A.canonicalDilation P).realize V n Y i
  let E := PermutationDecoder.evaluation (D.pre.game Y.graph D.order
    (OwfCommit.VerifiedSimulation.RoundRealization.contains D) Q) rfl D.witness_eq
  have bias := (E.guess (OwfCommit.GraphSimulation.edges_pos Y) le_rfl).bound nonneg hide
  have matched : E.matched = (A.canonicalDilation.round V P n X.vertices X.graph X.privateDim i).matchProbability ρ := by
    have eq := OwfCommit.VerifiedSimulation.RoundRealization.balanceEq D Q
    change E.matched = (A.canonicalDilation.round V P n Y.vertices Y.graph Y.privateDim i).matchProbability (jointToOperator Q.matrix) at eq
    rwa [show jointToOperator Q.matrix = ρ from flatten_asDensity ..] at eq
  have real : E.game.real = 1 := D.pre.real_eq_one _ _ _ Q
  rw [matched,real] at bias
  obtain ⟨l,u⟩ := abs_le.mp bias
  exact abs_le.mpr ⟨by dsimp only [Y] at l; linarith,by dsimp only [Y] at u; linarith⟩

end
end OwfCommit.MeasuredRewindError
