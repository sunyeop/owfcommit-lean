import OwfCommit.Simulation.PhysicalWorkspace
import OwfCommit.Quantum.KrausAmplitude
import OwfCommit.Simulation.InitializedRewind

/-!
# Generation and cost of the measured simulator

For each verifier a fixed compiler emits a circuit for every public round. The generator
may choose its own workspace. Correctness can be checked on the output of the matched
branch.
-/
namespace OwfCommit.MeasuredSimulator
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol Matrix RewindCircuit SequentialSoundness
open SimulatorCost VerifiedSimulation SZKApproximateRepeats VerifierSimulation
open scoped Classical ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (A : NativePrograms) (P : BitProtocol)
/-- The compiler's actual output is the block used by the physical program, which preserves
its designated subspace. -/
structure Generated where
  compiler : A.Verifier → RoundGenerator.Compiler
  program : A.Verifier → (J : Round) → PhysicalWorkspace.Program J.d
  emitted : ∀ V J, ((compiler V).result J).block = (program V J).block
  valid : ∀ V J, (program V J).Preserves

private def atWidth {p q : ℕ} (h : p = q) (word : FiniteFlagPhase.WireWord p) :
    FiniteFlagPhase.WireWord q := h ▸ word

private theorem assembled_cast {b c : GateStream.Block} (h : b = c) :
    atWidth (congrArg GateStream.Block.qubits h) (RoundGenerator.assembled b).word =
    (RoundGenerator.assembled c).word := by subst c; rfl

variable {A} in
def Generated.word (G : Generated A) (V : A.Verifier) (J : Round) :
    FiniteFlagPhase.WireWord (G.program V J).q :=
  atWidth (congrArg GateStream.Block.qubits (G.emitted V J)) (RoundGenerator.assembled ((G.compiler V).result J).block).word

variable {A} in
/-- On the initialized subspace the assembled gates implement the logical rewind in the
physical encoding. -/
theorem Generated.runs (G : Generated A) (V : A.Verifier) (J : Round) :
    let W := G.program V J
    let C := W.circuit (G.valid V J)
    run (G := FiniteGateSet.gates) (G.word V J) * (W.E * C.Z) = W.E * C.rewind := by
  dsimp only
  have words : G.word V J = (RoundGenerator.assembled (G.program V J).block).word :=
    assembled_cast (G.emitted V J)
  rw [words]
  exact (G.program V J).rewind (G.valid V J)

/-- The ideal matched operation agrees with the verifier's instrument on every private
matrix unit. The generated forward operation approximates the ideal one on the indicated
layout. -/
structure Registration extends Generated A where
  ideal : ∀ V J, unitaryGroup (Fin (program V J).work) ℂ
  measured : ∀ V J (i j : Fin J.d),
    let W := program V J
    let C := InitializedRewind.inLayout W.layout (ideal V J)
    KrausEquality.privateAction (KrausEquality.matchedKraus C) (Matrix.single i j 1) =
      KrausEquality.privateAction ((A.matchedInstrument V P J.n J.h J.graph J.d J.i).kraus true) (Matrix.single i j 1)
  prepared : ∀ V J, let W := program V J
    ‖(InitializedRewind.inLayout W.layout (ideal V J)).forward - (W.circuit (valid V J)).forward‖ ≤
      (1/2 : ℝ)^J.n / 10

variable {A P} in
/-- If the emitted circuit already agrees with the measured branch on all matrix units,
choose it as its own ideal circuit. -/
def Generated.exact (G : Generated A)
    (same : ∀ V J (i j : Fin J.d),
      KrausEquality.privateAction (KrausEquality.matchedKraus ((G.program V J).circuit (G.valid V J))) (Matrix.single i j 1) =
      KrausEquality.privateAction ((A.matchedInstrument V P J.n J.h J.graph J.d J.i).kraus true) (Matrix.single i j 1)) :
    Registration A P where
  toGenerated := G
  ideal V J := ⟨(G.program V J).restricted,(G.program V J).unitary (G.valid V J)⟩
  measured := same
  prepared V J := by dsimp only; rw [show (InitializedRewind.inLayout (G.program V J).layout
    ⟨(G.program V J).restricted,(G.program V J).unitary (G.valid V J)⟩).forward =
      ((G.program V J).circuit (G.valid V J)).forward from rfl,sub_self,norm_zero]; positivity

variable {A P} in
def Generated.ofEnvironments (G : Generated A)
    (U : ∀ V J, unitaryGroup (Fin (G.program V J).work) ℂ)
    (labels : ∀ V J, KrausAmplitude.Related
      (KrausEquality.matchedKraus (InitializedRewind.inLayout (G.program V J).layout (U V J)))
      ((A.matchedInstrument V P J.n J.h J.graph J.d J.i).kraus true))
    (prepared : ∀ V J, let W := G.program V J
      ‖(InitializedRewind.inLayout W.layout (U V J)).forward - (W.circuit (G.valid V J)).forward‖ ≤ (1/2 : ℝ)^J.n / 10) :
    Registration A P where
  toGenerated := G
  ideal := U
  measured V J := (labels V J).matrixUnits
  prepared := prepared

attribute [local irreducible] NativePrograms.matchedInstrument KrausEquality.privateAction KrausEquality.matchedKraus

namespace Registration
variable {A P} (S : Registration A P)

def logical (V : A.Verifier) (J : Round) : Circuit J.d :=
  InitializedRewind.inLayout (S.program V J).layout (S.ideal V J)

private theorem logical_matched (V : A.Verifier) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (S.logical V J).matchedOutput (jointToOperator ρ) =
    jointToOperator ((A.matchedInstrument V P J.n J.h J.graph J.d J.i).branch true ρ) :=
  KrausEquality.matchedOutput_eq_branch_of_matrixUnits (r := r) (S.logical V J)
    (A.matchedInstrument V P J.n J.h J.graph J.d J.i) (S.measured V J) ρ

attribute [local irreducible] RewindCircuit.Circuit.matchedOutput ClassicalInteraction.Instrument.branch
  NativePrograms.canonicalDilation

def dilation : A.FaithfulDilation where
  round V Q n h graph d i :=
    if Q = P then S.logical V ⟨n,h,graph,d,i⟩ else A.canonicalDilation.round V Q n h graph d i
  matched V Q n h graph d i r ρ := by
    by_cases eq : Q = P
    · subst Q
      simp only [ite_true]
      exact S.logical_matched V ⟨n,h,graph,d,i⟩ ρ
    · simp only [ite_eq_right eq]
      exact A.canonicalDilation.matched V Q n h graph d i r ρ

def rounds : RoundFamily A := fun V Q n h graph d i =>
  if Q = P then (S.program V ⟨n,h,graph,d,i⟩).instrument (S.valid V _) else SequentialVerifier.identity d

theorem round_gap (V : A.Verifier) (J : Round) :
    RoundGap (S.dilation.round V P J.n J.h J.graph J.d J.i).instrument
      (S.rounds V P J.n J.h J.graph J.d J.i) ((1/2 : ℝ)^J.n) := by
  let W := S.program V J
  let actual : unitaryGroup (Fin W.work) ℂ := ⟨W.restricted,W.unitary (S.valid V J)⟩
  have gap := InitializedRewind.effect_gap W.layout (S.ideal V J) actual
  have budget := S.prepared V J
  intro r ρ T hρ tr ht hc
  simp only [dilation,rounds,ite_true,PhysicalWorkspace.Program.instrument_eq,logical]
  exact (gap r ρ T hρ tr ht hc).trans (by
    change 10 * ‖(InitializedRewind.inLayout W.layout (S.ideal V J)).forward -
      (W.circuit (S.valid V J)).forward‖ ≤ _
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 10)).mp budget)

theorem guarantee : Guarantee A S.dilation S.rounds P := by
  intro V c k
  refine ⟨fun n => (1/2 : ℝ)^n,half_pow_negligible_linear (rounds := id)
    (Filter.Eventually.of_forall fun _ => le_rfl),?_⟩
  intro n X h i
  exact S.round_gap V ⟨n,X.vertices,X.graph,X.privateDim,i⟩

end Registration

namespace Generated
variable {A} (S : Generated A)

def time (V : A.Verifier) (J : Round) : ℕ :=
  let o := (S.compiler V).result J
  RoundGenerator.charge J o + o.block.qubits

/-- Sum all round charges over the prescribed number of repetitions. -/
def clock (V : A.Verifier) (n h : ℕ) (g : Graph h) (d : ℕ) : ℕ :=
  ∑ i : Fin (logSquaredRounds n), S.time V ⟨n,h,g,d,i⟩

/-- For each verifier, the complete repeated simulation has a polynomial bound in the graph
input size. -/
theorem polynomial : SimulatorCost.Polynomial id S.clock := by
  intro V
  obtain ⟨a,k,bound⟩ := (S.compiler V).polynomial
  have budget (J : Round) : S.time V J ≤ (2*a)*J.size^k := by
    have q : ((S.compiler V).result J).block.qubits ≤ RoundGenerator.charge J ((S.compiler V).result J) := by
      unfold RoundGenerator.charge
      omega
    change RoundGenerator.charge _ _ + _ ≤ _
    rw [Nat.mul_assoc,two_mul]
    exact Nat.add_le_add (bound J) (q.trans (bound J))
  refine ⟨2*a,2+k,fun n h g d => ?_⟩
  let t := size n h d
  have hr : logSquaredRounds n ≤ t^2 := (logSquaredRounds_le n).trans
    (Nat.pow_le_pow_left (show n+1 ≤ t by dsimp [t,size]; omega) _)
  calc
    S.clock V n h g d ≤ ∑ _i : Fin (logSquaredRounds n), (2*a)*t^k :=
      Finset.sum_le_sum fun i _ => budget ⟨n,h,g,d,i⟩
    _ = logSquaredRounds n * ((2*a)*t^k) := by simp
    _ ≤ t^2 * ((2*a)*t^k) := Nat.mul_le_mul_right _ hr
    _ = _ := by change t^2 * ((2*a)*t^k) = (2*a)*t^(2+k); rw [pow_add]; ring

theorem sourceClock_polynomial {K R} (D : ArgumentReduction.WitnessPreservingReduction K R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock D S.clock).time :=
  (SourceSimulator.registerClock D S.clock).polynomial S.polynomial

end Generated

namespace Registration
variable {A P} (S : Registration A P)

abbrev time := S.toGenerated.time
abbrev clock := S.toGenerated.clock

theorem polynomial : SimulatorCost.Polynomial id S.clock := S.toGenerated.polynomial

theorem sourceClock_polynomial {K R} (D : ArgumentReduction.WitnessPreservingReduction K R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock D S.clock).time :=
  S.toGenerated.sourceClock_polynomial D

end Registration
end
end OwfCommit.MeasuredSimulator
