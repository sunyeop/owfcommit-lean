import OwfCommit.Simulation.Implementation.ApproximateRound
import OwfCommit.Simulation.Implementation.ApproximateWord
import OwfCommit.Simulation.Implementation.ApproximateRepeats

/-! Compile the actual five-part rewind word with local gate tolerances, then
run those physical words in the sampled-honest simulator's round schedule. -/
namespace OwfCommit.SZKApproximateSimulator

open ClassicalInteraction GuessCircuitCost Matrix SimulatorCost VerifiedSimulation
open HamiltonianProtocol RewindCircuit SequentialSoundness VerifierSimulation
open SZKApproximateRepeats
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000

variable {A : NativePrograms} {G H : GateSet} {P : BitProtocol} (B : Backend A G P)

def idealCircuit (V : A.Verifier) (J : Round) : Circuit J.d :=
  B.faithfulDilation.round V P J.n J.h J.graph J.d J.i

abbrev dimension (V : A.Verifier) (J : Round) := J.d * (idealCircuit B V J).workspace

def idealWord (V : A.Verifier) (J : Round) : List (Step G (dimension B V J)) :=
  (B.code V J).word

def idealSlot (V : A.Verifier) (J : Round) (_ : Unit) : List (Step G (dimension B V J)) := idealWord B V J

abbrev Emitted (V : A.Verifier) (J : Round) := SZKPhysicalForward.emitted (idealSlot B V J)

def emittedWord (V : A.Verifier) (J : Round) : List (Step (Emitted B V J) (dimension B V J)) :=
  SZKPhysicalForward.emittedWord (idealSlot B V J) ()

@[simp] theorem emittedWord_length (V : A.Verifier) (J : Round) :
    (emittedWord B V J).length = (idealWord B V J).length := SZKPhysicalForward.emittedWord_length _ _

@[simp] theorem emittedWord_denotes (V : A.Verifier) (J : Round) :
    run (emittedWord B V J) = run (idealWord B V J) := SZKPhysicalForward.run_restrictWord _ _ _

/-- Assign each gate occurrence its share of the round's accuracy, including
all three forward/adjoint executions and both phase words. -/
def tolerance (V : A.Verifier) (J : Round) : ℝ :=
  (1 / 2 : ℝ)^J.n / (2 * ((idealWord B V J).length + 1))

/-- Replacements are unitary words in the target alphabet. Only emitted
instructions need a local approximation certificate. -/
structure Synthesis where
  localCode : ∀ (V : A.Verifier) (J : Round),
    SZKApproximateWord.Substitution (Emitted B V J) H (dimension B V J)
  precision : ∀ V J s, s ∈ emittedWord B V J →
    (localCode V J).error s.1 ≤ tolerance B V J

namespace Synthesis

variable {B} (D : Synthesis (H := H) B)

def word (V : A.Verifier) (J : Round) : List (Step H (dimension B V J)) :=
  (D.localCode V J).decode (emittedWord B V J)

def roundError (V : A.Verifier) (J : Round) : ℝ :=
  (D.localCode V J).totalError (emittedWord B V J)

theorem roundError_le (V : A.Verifier) (J : Round) : 2 * D.roundError V J ≤ (1 / 2 : ℝ)^J.n := by
  let m : ℝ := (idealWord B V J).length
  let ε := tolerance B V J
  have raw := List.sum_le_sum (l := emittedWord B V J)
    (f := fun s => (D.localCode V J).error s.1) (g := fun _ => ε) (D.precision V J)
  have sum : D.roundError V J ≤ m * ε := by
    simpa [m, roundError, SZKApproximateWord.Substitution.totalError, nsmul_eq_mul] using raw
  have e : 0 ≤ ε := by dsimp [ε, tolerance]; positivity
  calc
    _ ≤ 2 * (m * ε) := mul_le_mul_of_nonneg_left sum (by norm_num)
    _ ≤ 2 * ((m+1) * ε) := by gcongr; linarith
    _ = _ := by
      have dom : 0 < (2 : ℝ)*(m+1) := by dsimp [m]; positivity
      change 2 * ((m+1) * ((1/2 : ℝ)^J.n / (2*(m+1)))) = _
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt dom)]

theorem word_error (V : A.Verifier) (J : Round) (r p : ℕ) :
    ‖clm (extend p (extend r (run (idealWord B V J) - run (D.word V J))))‖ ≤ D.roundError V J := by
  let E := run (idealWord B V J) - run (D.word V J)
  have raw := (D.localCode V J).run_error (emittedWord B V J)
  change ‖run (D.word V J) - run (emittedWord B V J)‖ ≤ D.roundError V J at raw
  rw [emittedWord_denotes] at raw
  calc
    _ ≤ ‖clm (extend r E)‖ := SZKApproximateWord.norm_clm_extend_le p _
    _ ≤ ‖clm E‖ := SZKApproximateWord.norm_clm_extend_le r _
    _ ≤ _ := by
      change ‖run (idealWord B V J) - run (D.word V J)‖ ≤ _
      rw [norm_sub_rev]
      exact raw

/-- The round applies the actual target word to the original initialized input.
Its output channel includes the verifier memory and the same abort processing. -/
def roundAt (V : A.Verifier) (J : Round) : Instrument Unit J.d :=
  SZKApproximateRound.instrument (idealCircuit B V J) (D.word V J)

theorem round_gap (V : A.Verifier) (J : Round) :
    RoundGap (idealCircuit B V J).instrument (D.roundAt V J) ((1 / 2 : ℝ)^J.n) := by
  intro r ρ T hρ tr hT hc
  have h := SZKApproximateRound.effect_gap (idealCircuit B V J) (B.code V J) (D.word V J)
    (D.word_error V J) r ρ T hρ tr hT hc
  exact h.trans (D.roundError_le V J)

/-- At the configured bit protocol the simulator always runs the compiled
physical word. The catalog's other protocols retain the original behavior. -/
def rounds : RoundFamily A := fun V Q n h graph d i =>
  if Q = P then D.roundAt V ⟨n,h,graph,d,i⟩
  else (B.faithfulDilation.round V Q n h graph d i).instrument

theorem rounds_at (V : A.Verifier) (J : Round) :
    D.rounds V P J.n J.h J.graph J.d J.i = D.roundAt V J := by
  change (if P = P then _ else _) = _
  simp

theorem guarantee : Guarantee A B.faithfulDilation D.rounds P := by
  intro V c l
  refine ⟨fun n => (1/2 : ℝ)^n,
    half_pow_negligible_linear (rounds := id) (Filter.Eventually.of_forall fun _ => le_rfl), ?_⟩
  intro n X size i
  rw [D.rounds_at V ⟨n,X.vertices,X.graph,X.privateDim,i⟩]
  exact D.round_gap V ⟨n,X.vertices,X.graph,X.privateDim,i⟩

/-- Explicit additional synthesis error for the full sampled-honest view. -/
theorem traceDistance_le (V : A.Verifier) (n : ℕ) (X : TrueInput) :
    ((schedule A D.rounds).model.views P V V n X).traceDistance ≤
      ((SampledHonest.programsWith A B.faithfulDilation).schedule.model.views P V V n X).traceDistance +
        ENNReal.ofReal ((logSquaredRounds n : ℝ) * (1/2 : ℝ)^n) := by
  have locally (i : Fin (logSquaredRounds n)) :
      RoundGap (B.faithfulDilation.round V P n X.vertices X.graph X.privateDim i).instrument
        (D.rounds V P n X.vertices X.graph X.privateDim i) ((1/2 : ℝ)^n) := by
    rw [D.rounds_at V ⟨n,X.vertices,X.graph,X.privateDim,i⟩]
    exact D.round_gap V ⟨n,X.vertices,X.graph,X.privateDim,i⟩
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    SZKApproximateRepeats.traceDistance_le A B.faithfulDilation D.rounds P V n X
      (fun _ => (1/2 : ℝ)^n) locally

/-- The actual repeated simulator's source-graph view pays at most one dyadic
round budget per repetition on top of the ideal sampled-honest view. -/
theorem compiled_secure {M : SenderSemantics} (hide : StatisticallyHiding M.execution P) :
    ∀ (V : A.Verifier) (c l : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ n (X : TrueInput), X.vertices ≤ c * (n+1)^l →
        ((schedule A D.rounds).model.views P V V n X).traceDistance ≤ ε n :=
  SZKApproximateRepeats.compiled_secure A B.faithfulDilation D.rounds P hide D.guarantee

/-- Witness-preserving source compilation executes the same synthesized
rewind rounds and uses the existing statement-register readout. -/
theorem relation_secure {K R} (reduction : ArgumentReduction.WitnessPreservingReduction K R)
    {M : SenderSemantics} (hide : StatisticallyHiding M.execution P) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model reduction (schedule A D.rounds).model) P id :=
  SZKApproximateRepeats.relation_secure A B.faithfulDilation D.rounds P reduction hide D.guarantee

/-- Cost data for the same emitted words. Generation includes the cost of
producing the replacement in its requested direction. -/
structure LocalCost where
  generate : ∀ (V : A.Verifier) (J : Round), Step (Emitted B V J) (dimension B V J) → ℕ
  bound : ∀ V, ∃ c k : ℕ, ∀ J s, s ∈ emittedWord B V J →
    ((D.localCode V J).word s.1).length + generate V J s ≤ c * J.size^k

namespace LocalCost

variable {D} (L : LocalCost D)

def roundCost (V : A.Verifier) (J : Round) : ℕ :=
  B.overhead V J + (D.word V J).length + ((emittedWord B V J).map (L.generate V J)).sum

private theorem roundCost_le (V : A.Verifier) (J : Round) (q : ℕ)
    (each : ∀ s ∈ emittedWord B V J, ((D.localCode V J).word s.1).length + L.generate V J s ≤ q) :
    L.roundCost V J ≤ (B.overhead V J + (idealWord B V J).length) * (q+1) := by
  let l := emittedWord B V J
  have length (s : Step (Emitted B V J) (dimension B V J)) :
      ((D.localCode V J).decodeStep s).length = ((D.localCode V J).word s.1).length := by
    cases direction : s.2 <;> simp [SZKApproximateWord.Substitution.decodeStep, direction, backward]
  have decoded : (D.word V J).length = (l.map fun s => ((D.localCode V J).word s.1).length).sum := by
    change (l.flatMap (D.localCode V J).decodeStep).length = _
    rw [List.length_flatMap]
    simp only [length]
  have sums := List.sum_le_sum (l := l)
    (f := fun s => ((D.localCode V J).word s.1).length + L.generate V J s) (g := fun _ => q) each
  have combined : (D.word V J).length + (l.map (L.generate V J)).sum ≤ (idealWord B V J).length*q := by
    rw [decoded, ← List.sum_map_add]
    simpa [l, Nat.mul_comm] using sums
  calc
    _ ≤ B.overhead V J + (idealWord B V J).length*q := by
      simpa only [roundCost, l, Nat.add_assoc] using Nat.add_le_add_left combined (B.overhead V J)
    _ ≤ _ := by rw [Nat.mul_succ, Nat.add_mul]; omega

/-- Count the target gates and generation actually used by the repeated simulator. -/
def clock (V : A.Verifier) (n h : ℕ) (graph : Graph h) (d : ℕ) : ℕ :=
  ∑ i : Fin (logSquaredRounds n), L.roundCost V ⟨n,h,graph,d,i⟩

theorem clock_polynomial : SimulatorCost.Polynomial id L.clock := by
  intro V
  obtain ⟨a,k,ha⟩ := B.polynomial V
  obtain ⟨b,l,hb⟩ := L.bound V
  refine ⟨a*(b+1),k+l,fun n h graph d => ?_⟩
  let R := size n h d
  have pos : 1 ≤ R := by dsimp [R, size]; omega
  have sum : L.clock V n h graph d ≤ B.clock V n h graph d * (b*R^l+1) := by
    rw [clock, Backend.clock, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => L.roundCost_le V ⟨n,h,graph,d,i⟩ _ (hb _))
  have mul := Nat.mul_le_mul (ha n h graph d) (show b*R^l+1 ≤ (b+1)*R^l by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ pos) _)
  exact sum.trans (mul.trans_eq (by change (a*R^k)*((b+1)*R^l) = a*(b+1)*R^(k+l); rw [pow_add]; ring))

theorem sourceClock_polynomial {K R} (reduction : ArgumentReduction.WitnessPreservingReduction K R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock reduction L.clock).time :=
  (SourceSimulator.registerClock reduction L.clock).polynomial L.clock_polynomial

end LocalCost
end Synthesis
end
end OwfCommit.SZKApproximateSimulator
