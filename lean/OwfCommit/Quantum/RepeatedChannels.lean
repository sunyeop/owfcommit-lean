import OwfCommit.Quantum.OutputChannel
import OwfCommit.Simulation.GraphSimulation

/-!
# Repeated verifier channels

In hybrid `i`, the first `i` channels are simulated and the rest are real.
The two experiments at a switch start their changed round in the same state.
All later real channels pull the terminal effect back to the same local effect.
-/

namespace OwfCommit.RepeatedChannels

open OutputChannel SimulationBounds ClassicalInteraction VerifierSimulation Matrix
open scoped ComplexOrder Kronecker

noncomputable section

structure Pair (d : ℕ) where
  real : Channel d d
  simulated : Channel d d

private def flatten (d r : ℕ) : JointOperator d r ≃ₐ[ℂ] Operator (d * r) :=
  Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv

private theorem flatten_conj {d r : ℕ} (A : JointOperator d r) :
    flatten d r Aᴴ = (flatten d r A)ᴴ := rfl

private theorem lift_conj_mul {d r : ℕ} (K : Operator d) :
    (extendReference d r K)ᴴ * extendReference d r K = extendReference d r (Kᴴ * K) := by
  change (K ⊗ₖ (1 : Operator r))ᴴ * (K ⊗ₖ (1 : Operator r)) = (Kᴴ * K) ⊗ₖ (1 : Operator r)
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- Apply a private channel while acting by the identity on the reference. -/
def liftPrivate {d : ℕ} (C : Channel d d) (r : ℕ) : Channel (d * r) (d * r) where
  rank := C.rank
  kraus j := flatten d r (extendReference d r (C.kraus j))
  complete := by
    calc
      _ = flatten d r (∑ j, extendReference d r ((C.kraus j)ᴴ * C.kraus j)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← lift_conj_mul, map_mul, flatten_conj]
      _ = _ := by
        rw [← map_sum, C.complete]
        change flatten d r ((1 : Operator d) ⊗ₖ (1 : Operator r)) = 1
        rw [Matrix.one_kronecker_one, map_one]

def ofInstrument {d : ℕ} (I : Instrument Unit d) : Channel d d where
  rank := I.rank ()
  kraus := I.kraus ()
  complete := by simpa using I.complete

theorem liftPrivate_apply_instrument {d r : ℕ} (I : Instrument Unit d) (ρ : JointOperator d r) :
    (liftPrivate (ofInstrument I) r).apply (jointToOperator ρ) = jointToOperator (I.branch () ρ) := by
  let K j := extendReference d r (I.kraus () j)
  change (∑ j, flatten d r (K j) * flatten d r ρ * (flatten d r (K j))ᴴ) =
    flatten d r (∑ j, K j * ρ * (K j)ᴴ)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_mul, flatten_conj]

def Pair.select {d : ℕ} (C : Pair d) (b : Bool) : Channel d d :=
  if b then C.simulated else C.real

/-- Apply the selected private channels in chronological order. -/
def run {d : ℕ} (choose : Pair d → Channel d d) : List (Pair d) → Operator d → Operator d
  | [], ρ => ρ
  | C :: rest, ρ => run choose rest ((choose C).apply ρ)

private theorem run_append {d : ℕ} (choose : Pair d → Channel d d)
    (first rest : List (Pair d)) (ρ : Operator d) :
    run choose (first ++ rest) ρ = run choose rest (run choose first ρ) := by
  induction first generalizing ρ with
  | nil => rfl
  | cons C first ih => exact ih ((choose C).apply ρ)

private theorem run_pos {d : ℕ} (choose : Pair d → Channel d d) (L : List (Pair d))
    {ρ : Operator d} (hρ : ρ.PosSemidef) : (run choose L ρ).PosSemidef := by
  induction L generalizing ρ with
  | nil => exact hρ
  | cons C rest ih => exact ih ((choose C).apply_pos hρ)

private theorem run_trace {d : ℕ} (choose : Pair d → Channel d d) (L : List (Pair d))
    (ρ : Operator d) : (run choose L ρ).trace = ρ.trace := by
  induction L generalizing ρ with
  | nil => rfl
  | cons C rest ih => exact (ih _).trans ((choose C).trace_apply ρ)

private def pull {d : ℕ} : List (Pair d) → Operator d → Operator d
  | [], T => T
  | C :: rest, T => C.real.pullback (pull rest T)

private theorem pull_pos {d : ℕ} (L : List (Pair d)) {T : Operator d} (ht : T.PosSemidef) :
    (pull L T).PosSemidef := by
  induction L with
  | nil => exact ht
  | cons C rest ih => exact C.real.pullback_pos ih

private theorem pull_complement_pos {d : ℕ} (L : List (Pair d)) {T : Operator d}
    (ht : (1 - T).PosSemidef) : (1 - pull L T).PosSemidef := by
  induction L with
  | nil => exact ht
  | cons C rest ih => exact C.real.pullback_complement_pos ih

private theorem pull_dual {d : ℕ} (L : List (Pair d)) (T ρ : Operator d) :
    (T * run Pair.real L ρ).trace = (pull L T * ρ).trace := by
  induction L generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    exact (ih _).trans (C.real.trace_dual (pull rest T) ρ)

/-- The same padded register is used in every round. It can include a
classical transcript, abort state, and entangled reference. -/
structure Experiment (d : ℕ) where
  rounds : List (Pair d)
  initial : Operator d
  initial_pos : initial.PosSemidef
  initial_trace : initial.trace = 1

namespace Experiment

variable {d : ℕ} (E : Experiment d)

abbrev length : ℕ := E.rounds.length

abbrev views : ReceiverViews where
  dim := d
  state b := run (·.select b) E.rounds E.initial
  positive b := run_pos (·.select b) E.rounds E.initial_pos
  normalized b := (run_trace (·.select b) E.rounds E.initial).trans E.initial_trace

/-- The reachable input to round `i` after simulating `i` earlier rounds. -/
def prefixState (i : ℕ) : Operator d := run Pair.simulated (E.rounds.take i) E.initial

theorem prefixState_pos (i : ℕ) : (E.prefixState i).PosSemidef := run_pos _ _ E.initial_pos

theorem prefixState_trace (i : ℕ) : (E.prefixState i).trace = 1 :=
  (run_trace _ _ _).trans E.initial_trace

theorem prefixState_succ (i : ℕ) (hi : i < E.length) :
    E.prefixState (i + 1) = E.rounds[i].simulated.apply (E.prefixState i) := by
  rw [prefixState, List.take_succ_eq_append_getElem hi, run_append]
  rfl

/-- The same test is pulled back through the real suffix in both adjacent hybrids. -/
def suffixEffect (i : ℕ) (T : Operator d) : Operator d := pull (E.rounds.drop (i + 1)) T

theorem suffixEffect_pos (i : ℕ) {T : Operator d} (ht : T.PosSemidef) :
    (E.suffixEffect i T).PosSemidef := pull_pos _ ht

theorem suffixEffect_complement_pos (i : ℕ) {T : Operator d} (ht : (1 - T).PosSemidef) :
    (1 - E.suffixEffect i T).PosSemidef := pull_complement_pos _ ht

def hybridState (i : ℕ) : Operator d := run Pair.real (E.rounds.drop i) (E.prefixState i)

@[simp] theorem hybridState_zero : E.hybridState 0 = E.views.state false := rfl

@[simp] theorem hybridState_last : E.hybridState E.length = E.views.state true := by
  simp only [hybridState, prefixState, List.drop_length, List.take_length, run]
  rfl

def score (T : Operator d) (i : ℕ) : ℝ := (T * E.hybridState i).trace.re

def roundScore (i : ℕ) (hi : i < E.length) (U : Operator d) (b : Bool) : ℝ :=
  (U * (E.rounds[i].select b).apply (E.prefixState i)).trace.re

def localScore (i : ℕ) (hi : i < E.length) (T : Operator d) (b : Bool) : ℝ :=
  E.roundScore i hi (E.suffixEffect i T) b

theorem score_eq_real (T : Operator d) (i : ℕ) (hi : i < E.length) :
    E.score T i = E.localScore i hi T false := by
  rw [score, hybridState, List.drop_eq_getElem_cons hi, run, pull_dual]
  rfl

theorem score_succ_eq_simulated (T : Operator d) (i : ℕ) (hi : i < E.length) :
    E.score T (i + 1) = E.localScore i hi T true := by
  rw [score, hybridState, E.prefixState_succ i hi, pull_dual]
  rfl

theorem adjacent_gap (T : Operator d) (i : ℕ) (hi : i < E.length) :
    E.score T i - E.score T (i + 1) = E.localScore i hi T false - E.localScore i hi T true :=
  congrArg₂ (· - ·) (E.score_eq_real T i hi) (E.score_succ_eq_simulated T i hi)

theorem effectGap_eq (T : Operator d) : E.views.effectGap T = E.score T 0 - E.score T E.length := by
  refine (E.views.effectGap_eq_acceptanceDifference T).trans ?_
  simp only [score, E.hybridState_zero, E.hybridState_last]

/-- Supply the single-round gate proof at the normalized reachable prefix
and its pulled-back test. Both hybrid identities follow from the channels. -/
theorem toRounds (P : BitProtocol) (n m : ℕ) (η : ℝ)
    (gate : ∀ (T : Operator d), T.PosSemidef → (1 - T).PosSemidef →
      ∀ (i : ℕ) (hi : i < E.length),
        Nonempty (Round P n m (E.localScore i hi T false) (E.localScore i hi T true) η)) :
    Rounds P n m E.length E.views η where
  history T ht hc := by
    refine ⟨E.score T, E.effectGap_eq T, fun i hi => ?_⟩
    rw [E.score_eq_real T i hi, E.score_succ_eq_simulated T i hi]
    exact gate T ht hc i hi

end Experiment

abbrev PrivatePair (d : ℕ) := Instrument Unit d × Instrument Unit d

def PrivatePair.lift {d : ℕ} (r : ℕ) (C : PrivatePair d) : Pair (d * r) :=
  ⟨liftPrivate (ofInstrument C.1) r, liftPrivate (ofInstrument C.2) r⟩

/-- Interpret private per-round channels on the input's arbitrary joint
state. The reference is left untouched at every round. -/
def Experiment.ofInstruments (X : TrueInput) (L : List (PrivatePair X.privateDim)) :
    Experiment (X.privateDim * X.referenceDim) where
  rounds := L.map (PrivatePair.lift X.referenceDim)
  initial := jointToOperator X.initial
  initial_pos := jointToOperator_pos X.initial_pos
  initial_trace := (trace_jointToOperator _).trans X.initial_trace

/-- Real rounds receive the graph and witness. The simulated rounds use the
    graph and the compiled verifier, with all prior messages kept in private
    memory. Neither program receives the input density matrix. -/
structure Programs (V : ViewModel) where
  compile : V.Verifier → V.Simulator
  realRound : V.Verifier → (n h : ℕ) → HamiltonianProtocol.Graph h → HamiltonianProtocol.Cycle h →
    (d : ℕ) → Fin (SequentialSoundness.logSquaredRounds n) → Instrument Unit d
  simulatedRound : V.Simulator → (n h : ℕ) → HamiltonianProtocol.Graph h →
    (d : ℕ) → Fin (SequentialSoundness.logSquaredRounds n) → Instrument Unit d

def Programs.experiment {V} (L : Programs V) (A : V.Verifier) (n : ℕ) (X : TrueInput) :
    Experiment (X.privateDim * X.referenceDim) :=
  Experiment.ofInstruments X (List.ofFn fun i =>
    (L.realRound A n X.vertices X.graph X.witness X.privateDim i,
     L.simulatedRound (L.compile A) n X.vertices X.graph X.privateDim i))

@[simp] theorem Programs.length_experiment {V} (L : Programs V) (A : V.Verifier) (n : ℕ)
    (X : TrueInput) : (L.experiment A n X).length = SequentialSoundness.logSquaredRounds n := by
  simp [Programs.experiment, Experiment.ofInstruments, Experiment.length]

structure Simulation (V : ViewModel) (P : BitProtocol) extends Programs V where
  output : ∀ A n X b, (V.views P A (compile A) n X).state b =
    (toPrograms.experiment A n X).views.state b
  localCircuit : ∀ A n X, let E := toPrograms.experiment A n X
    ∀ (i : ℕ) (hi : i < E.length) (U : Operator (X.privateDim * X.referenceDim)),
      U.PosSemidef → (1 - U).PosSemidef →
      Nonempty (GraphSimulation.RoundCircuit P n X (E.roundScore i hi U false) (E.roundScore i hi U true))

def Simulation.toSimulation {V P} (L : Simulation V P) : GraphSimulation.Simulation V P where
  compile := L.compile
  gates A n X T hT hC := by
    change Operator (X.privateDim * X.referenceDim) at T
    let E := L.toPrograms.experiment A n X
    have hlen : E.length = SequentialSoundness.logSquaredRounds n := L.length_experiment A n X
    refine ⟨E.score T, ?_, fun i hi => ?_⟩
    · refine ((V.views P A (L.compile A) n X).effectGap_eq_acceptanceDifference T).trans ?_
      let test (ρ : Operator (X.privateDim * X.referenceDim)) := (T * ρ).trace.re
      have heq := congrArg₂ (fun a b => test a - test b) (L.output A n X false) (L.output A n X true)
      refine heq.trans ((E.views.effectGap_eq_acceptanceDifference T).symm.trans ?_)
      exact hlen ▸ E.effectGap_eq T
    · have h : i < E.length := hlen.symm ▸ hi
      rw [E.score_eq_real T i h, E.score_succ_eq_simulated T i h]
      exact L.localCircuit A n X i h (E.suffixEffect i T) (E.suffixEffect_pos i hT)
        (E.suffixEffect_complement_pos i hC)

end

end OwfCommit.RepeatedChannels
