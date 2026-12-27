import OwfCommit.Transcripts.Encoding.Simulation
import OwfCommit.Transcripts.Simulation.Circuit

/-!
# Predicting a bounded transcript from retained memory

An external observer can record every event even when the verifier
erases its copy. To recover that record by measuring the output of the
retained simulator, we use a predictor for the buffer on the real state.
The same predictor also suffices for every statistic computed by replay.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge ClassicalInteraction Matrix VerifiedSimulation
open ArgumentReduction RelationExecution OutputChannel CompiledViews CompactReceiver
open CircuitSimulator (Algorithm)
open CircuitSimulatorTrace (wires)
open scoped ComplexOrder ENNReal
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {d k m r : ℕ}

theorem decodes_relabel (f : Fin k → Fin m) {label : Fin d → Fin k}
    {σ : JointOperator (d*k) r} (h : Decodes label σ) :
    Decodes (f ∘ label) (∑ b, attach (f b) (sector b b σ)) := by
  intro i a u ne
  rw [← sector_entry a a (∑ b, attach (f b) (sector b b σ)) i i u u,sector_sum,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro b _
  rw [sector_attach]
  split
  · rename_i eq
    rw [sector_entry]
    exact h i b u fun bad => ne (eq.1.trans (congrArg f bad))
  · rfl

/-- Grouping several classical outcomes can only reduce the error of
a predictor. No measurement is made on the verifier's reference. -/
theorem error_relabel (f : Fin k → Fin m) (label : Fin d → Fin k)
    (σ : JointOperator (d*k) r) (pos : σ.PosSemidef) :
    predictionError (f ∘ label) (∑ b, attach (f b) (sector b b σ)) ≤
      predictionError label σ := by
  let τ := ∑ b, attach (f b) (sector b b σ)
  unfold predictionError
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  let w (b : Fin k) := (σ (finProdFinEquiv (i,b),u) (finProdFinEquiv (i,b),u)).re
  have nonneg (b : Fin k) : 0 ≤ w b :=
    (Complex.nonneg_iff.mp (pos.diag_nonneg (i := (finProdFinEquiv (i,b),u)))).1
  have group (a : Fin m) :
      (if a = (f ∘ label) i then 0 else
        (τ (finProdFinEquiv (i,a),u) (finProdFinEquiv (i,a),u)).re) =
      ∑ b, if a = f b then (if f b = f (label i) then 0 else w b) else 0 := by
    by_cases eq : a = f (label i)
    · rw [Function.comp_apply,ite_eq_left eq]
      symm
      apply Finset.sum_eq_zero
      intro b _
      by_cases e : a = f b
      · rw [ite_eq_left e,ite_eq_left (e.symm.trans eq)]
      · rw [ite_eq_right e]
    · rw [Function.comp_apply,ite_eq_right eq,← sector_entry a a τ i i u u]
      dsimp only [τ]
      rw [sector_sum,Matrix.sum_apply,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases e : a = f b
      · rw [sector_attach,ite_eq_left ⟨e,e⟩,sector_entry,ite_eq_left e,
          ite_eq_right (fun x => eq (e.trans x))]
      · rw [sector_attach,ite_eq_right (fun x => e x.1),ite_eq_right e]
        rfl
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => group a)) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  change _ ≤ if b = label i then 0 else w b
  by_cases t : b = label i
  · simp [t]
  by_cases eq : f b = f (label i)
  · simp [t,eq,nonneg]
  · simp [t,eq]

variable {K R} (D : WitnessPreservingReduction K R) (A : NativePrograms)
  (V : A.Verifier) (P : BitProtocol) (n : ℕ) (X : TrueSample R) (B : ℕ)

private theorem real_positive (δ : Update m) (a : Fin m) :
    (sourceReal D A V P n X δ a).PosSemidef := by
  let σ := sourceReal D A V P n X δ a
  have pos : (jointToOperator σ).PosSemidef := by
    rw [show jointToOperator σ = _ from (source_real D A V P n X δ a).symm]
    exact (sourceViews D A V P n X δ a).positive false
  have back : (jointToOperator σ).submatrix finProdFinEquiv finProdFinEquiv = σ := by
    ext i j : 1
    simp only [jointToOperator,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change σ.PosSemidef
  exact back ▸ pos.submatrix finProdFinEquiv

/-- On a fitting execution, the ability to predict the bounded register
and to predict the table label are equivalent at any prescribed error.
This comparison concerns existence, with no complexity claim for either
change of labels. -/
theorem predictions_iff (cap : Bounded D A V P n X B) (e : ℝ) :
    (∃ label : Fin X.privateDim → Register B,
      predictionError label (real D A V P n X B) ≤ e) ↔
    (∃ label : Fin X.privateDim → Fin (logFor A V P n D X).width,
      predictionError label (fullReal A V P n D X) ≤ e) := by
  let L := logFor A V P n D X
  constructor
  · rintro ⟨label,h⟩
    let f (b : Register B) := feed L.update L.initial ((log B).decode b)
    refine ⟨f ∘ label,?_⟩
    unfold fullReal
    rw [replay D A V P n X B (log_reads B) cap]
    exact (error_relabel f label _ (real_positive D A V P n X (update B) (start B))).trans h
  · rintro ⟨label,h⟩
    let f (b : Fin L.width) := feed (update B) (start B) (L.decode b)
    refine ⟨f ∘ label,?_⟩
    unfold real
    rw [TranscriptBridge.replay A V P n D X]
    exact (error_relabel f label _ (real_positive D A V P n X L.update L.initial)).trans h

/-- When the transcript fits, a basis label recovering the bounded buffer
exists exactly when one recovering the complete log exists. -/
theorem decodes_iff (cap : Bounded D A V P n X B) :
    (∃ label : Fin X.privateDim → Register B, Decodes label (real D A V P n X B)) ↔
    (∃ label : Fin X.privateDim → Fin (logFor A V P n D X).width,
      Decodes label (fullReal A V P n D X)) := by
  let L := logFor A V P n D X
  constructor
  · rintro ⟨label,h⟩
    let f (b : Register B) := feed L.update L.initial ((log B).decode b)
    refine ⟨f ∘ label,?_⟩
    unfold fullReal
    rw [replay D A V P n X B (log_reads B) cap]
    exact decodes_relabel f h
  · rintro ⟨label,h⟩
    let f (b : Fin L.width) := feed (update B) (start B) (L.decode b)
    refine ⟨f ∘ label,?_⟩
    unfold real
    rw [TranscriptBridge.replay A V P n D X]
    exact decodes_relabel f h

/-- Decode a predicted buffer and replay any finite log update. The resulting
statistic can be wrong only when the buffer prediction was wrong. -/
theorem predicted_replay (H : Processor) (cap : Bounded D A V P n X B)
    (label : Fin X.privateDim → Register B) (δ : Update m) (a : Fin m) :
    predictionError (fun i => feed δ a ((H.log B).decode (label i)))
      (sourceReal D A V P n X δ a) ≤ predictionError label (real D A V P n X B) := by
  rw [replay D A V P n X B (H.reads B) cap δ a]
  exact error_relabel (fun b => feed δ a ((H.log B).decode b)) label _
    (real_positive D A V P n X (update B) (start B))

variable {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (N : CompactVerifier.Programs Hs Ms)
  (rounds : SZKApproximateRepeats.RoundFamily (N.toWire F L))
  (alg : N.Verifier → Algorithm)
local notation "A₀" => N.toWire F L

/-- A single accurate prediction of the buffer on the *real* output
suffices for every replay measurement on the actual circuit simulator.
The cost of an arbitrary final measurement is separate. -/
theorem circuit_replay (H : Processor) (logs : CircuitLogs D F L N rounds P alg)
    (v : N.Verifier) (C k : ℕ) (e : ℕ → ℝ)
    (small : Negligible (fun n => ENNReal.ofReal (e n))) :
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      ∀ B, Bounded D A₀ v P n X B →
        ∀ field : Fin (2^wires X.privateDim) → Register B,
          predictionError (restrictField X.privateDim field) (real D A₀ v P n X B) ≤ e n →
          ∀ m (δ : Update m) (a : Fin m),
            (circuitViews D F L N rounds P v (alg v) n X δ a
              (fun i => feed δ a ((H.log B).decode (field i)))).traceDistance ≤ ε n := by
  obtain ⟨ε,negl,ok⟩ := logs.2 v C k e small
  refine ⟨ε,negl,?_⟩
  intro n X hx B cap field good m δ a
  apply ok n X hx m δ a
  exact (predicted_replay D A₀ v P n X B H cap (restrictField X.privateDim field) δ a).trans good

end
end OwfCommit.TranscriptBuffer
