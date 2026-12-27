import OwfCommit.Model.ClassicalMessageTheorem
import OwfCommit.Arguments.Graph.HamiltonianProtocol
import OwfCommit.Arguments.Soundness.SequentialSoundness
import OwfCommit.Simulation.SimulationBounds

/-!
# Verifier views and uniform statistical simulation

The experiments return the verifier's private register together with an untouched
reference. The initial registers may be entangled. Messages saved in the private
register are part of the returned view. The model does not append an independent copy of
the public transcript.

The simulator receives the public graph. Its channel is chosen independently of the
witness and the initial joint state.
-/

namespace OwfCommit.VerifierSimulation

open Filter ClassicalInteraction HamiltonianProtocol SimulationBounds SequentialSoundness
open scoped ENNReal ComplexOrder

noncomputable section

/-- A graph with a certified cycle and a normalized joint state on the private and reference
registers. -/
structure TrueInput where
  vertices : ℕ
  graph : Graph vertices
  witness : Cycle vertices
  validCycle : IsCycle witness
  containsCycle : Contains graph witness
  privateDim : ℕ
  referenceDim : ℕ
  initial : JointOperator privateDim referenceDim
  initial_pos : initial.PosSemidef
  initial_trace : initial.trace = 1

/-- The program types and their channel interpretation come from the
computational backend. Both channels preserve the private register size
after padding. Instruments with sole outcome `Unit` describe channels. -/
structure ViewModel where
  Verifier : Type
  Simulator : Type
  real : Verifier → BitProtocol → ℕ → (h : ℕ) → Graph h → Cycle h →
    (privateDim : ℕ) → Instrument Unit privateDim
  simulated : Simulator → BitProtocol → ℕ → (h : ℕ) → Graph h →
    (privateDim : ℕ) → Instrument Unit privateDim

namespace ViewModel

variable (V : ViewModel)

private def channel (P : BitProtocol) (A : V.Verifier) (S : V.Simulator) (n : ℕ)
    (X : TrueInput) (simulate : Bool) : Instrument Unit X.privateDim :=
  if simulate then V.simulated S P n X.vertices X.graph X.privateDim
    else V.real A P n X.vertices X.graph X.witness X.privateDim

/-- Index the real state by `false` and the simulated state by `true`. Both channels extend
their Kraus operators by the identity on the reference. -/
def views (P : BitProtocol) (A : V.Verifier) (S : V.Simulator) (n : ℕ)
    (X : TrueInput) : ReceiverViews where
  dim := X.privateDim * X.referenceDim
  state b := jointToOperator ((V.channel P A S n X b).branch () X.initial)
  positive b := jointToOperator_pos (Instrument.branch_pos _ _ X.initial_pos)
  normalized b := by
    rw [trace_jointToOperator]
    simpa [X.initial_trace] using (V.channel P A S n X b).sum_branch_trace X.initial

@[simp] theorem real_view (P : BitProtocol) (A : V.Verifier) (S : V.Simulator)
    (n : ℕ) (X : TrueInput) : (V.views P A S n X).state false =
      jointToOperator ((V.real A P n X.vertices X.graph X.witness X.privateDim).branch () X.initial) :=
  rfl

@[simp] theorem simulated_view (P : BitProtocol) (A : V.Verifier) (S : V.Simulator)
    (n : ℕ) (X : TrueInput) : (V.views P A S n X).state true =
      jointToOperator ((V.simulated S P n X.vertices X.graph X.privateDim).branch () X.initial) :=
  rfl

/-- One simulator per verifier works for all true inputs and auxiliary
states. For each polynomial vertex bound, a single negligible function
bounds the distance at every security parameter. -/
def StatisticalSimulation (P : BitProtocol) : Prop :=
  ∀ A : V.Verifier, ∃ S : V.Simulator, ∀ C l : ℕ,
    ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ (n : ℕ) (X : TrueInput),
      X.vertices ≤ C * (n + 1) ^ l → (V.views P A S n X).traceDistance ≤ ε n

end ViewModel

/-- The compiler chooses a simulator for each verifier. The certificates identify the round
hybrids with its two channel outputs and control the sampler error uniformly over each
polynomial graph-size bound. -/
structure SimulatorRealization (V : ViewModel) (P : BitProtocol) where
  compile : V.Verifier → V.Simulator
  certificates : ∀ (A : V.Verifier) (C l : ℕ),
    ∃ (m : ℕ → ℕ) (η : ℕ → ℝ) (a : ℕ), (∀ᶠ n in atTop, m n ≤ (n + 1) ^ a) ∧
      (∀ n, 0 ≤ η n) ∧ Negligible (fun n => ENNReal.ofReal (η n)) ∧
      ∀ᶠ n in atTop, ∀ X : TrueInput, X.vertices ≤ C * (n + 1) ^ l →
        Nonempty (Rounds P n (m n) (logSquaredRounds n) (V.views P A (compile A) n X) (η n))

theorem SimulatorRealization.compiled_secure {V : ViewModel} {P : BitProtocol} {B : SenderSemantics}
    (D : SimulatorRealization V P) (hHiding : StatisticallyHiding B.execution P) :
    ∀ (A : V.Verifier) (C l : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ n (X : TrueInput), X.vertices ≤ C * (n+1)^l →
        (V.views P A (D.compile A) n X).traceDistance ≤ ε n := by
  obtain ⟨ε, hε, hhide⟩ := hHiding
  intro A C l
  obtain ⟨m, η, a, hm, hη0, hη, hcert⟩ := D.certificates A C l
  let worst (n : ℕ) := ⨆ X : {X : TrueInput // X.vertices ≤ C * (n + 1) ^ l},
    (V.views P A (D.compile A) n X.val).traceDistance
  refine ⟨worst, ?_, fun n X hX => le_iSup (fun Y : {Y : TrueInput // Y.vertices ≤ C * (n+1)^l} =>
    (V.views P A (D.compile A) n Y.val).traceDistance) ⟨X, hX⟩⟩
  let δ (n : ℕ) : ℝ≥0∞ := (m n : ℝ≥0∞) * ε n + ENNReal.ofReal (η n)
  have hδ : Negligible δ := by
    apply negligible_of_eventual_upper_bound ((negligible_shifted_pow_mul hε a).add hη)
    apply hm.mono
    intro n hn
    change δ n ≤ (↑(n + 1) : ℝ≥0∞) ^ a * ε n + ENNReal.ofReal (η n)
    have hcast : (m n : ℝ≥0∞) ≤ (↑(n + 1) : ℝ≥0∞) ^ a := by exact_mod_cast hn
    exact add_le_add (mul_le_mul_left hcast _) le_rfl
  have hsmall : ∀ᶠ n in atTop, ε n < 1 := by
    simpa only [pow_zero] using (negligible_iff_eventually_lt_inv_pow.mp hε) 0
  apply negligible_of_eventual_upper_bound (negligible_shifted_pow_mul hδ 3)
  filter_upwards [hcert, hsmall, eventually_ge_atTop (6 : ℕ)] with n hn hεn h6
  apply iSup_le
  rintro ⟨X, hX⟩
  obtain ⟨certificate⟩ := hn X hX
  have hεeq : ENNReal.ofReal (ε n).toReal = ε n :=
    ENNReal.ofReal_toReal (hεn.trans_le le_top).ne
  have hrealHide (R : QuantumReceiver) :
      (ClassicalInteraction.views P n R).traceDistance ≤ ENNReal.ofReal (ε n).toReal := by
    rw [hεeq]
    exact hhide n R
  have hk : (logSquaredRounds n : ℝ≥0∞) * 7 ≤ (↑(n + 1) : ℝ≥0∞) ^ 3 := by
    have hk' : logSquaredRounds n * 7 ≤ (n + 1) ^ 3 := calc
      _ ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul (logSquaredRounds_le n) (by omega)
      _ = _ := (pow_succ _ _).symm
    exact_mod_cast hk'
  calc
    _ ≤ ENNReal.ofReal ((logSquaredRounds n : ℝ) *
        (7 * ((m n : ℝ) * (ε n).toReal + η n))) :=
      certificate.distance_le ENNReal.toReal_nonneg (hη0 n) hrealHide
    _ = ((logSquaredRounds n : ℝ≥0∞) * 7) * δ n := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num : 0 ≤ (7 : ℝ)),
        ENNReal.ofReal_add (by positivity) (hη0 n), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, hεeq]
      simp only [δ, mul_assoc]
    _ ≤ _ := mul_le_mul_left hk _

theorem SimulatorRealization.secure {V : ViewModel} {P : BitProtocol} {B : SenderSemantics}
    (D : SimulatorRealization V P) (hHiding : StatisticallyHiding B.execution P) :
    V.StatisticalSimulation P :=
  fun A => ⟨D.compile A,D.compiled_secure hHiding A⟩

end

end OwfCommit.VerifierSimulation
