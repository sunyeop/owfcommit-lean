import OwfCommit.Circuits.Realization.GeneratedLayout
import OwfCommit.Simulation.RewindFlags
import OwfCommit.Simulation.RewindSubspaceError
import OwfCommit.Simulation.PaddedSimulatorRound

/-! Fixed classical programs generate the physical rewind and any register preparation
from the verifier's public input. The phase words act on addressed flag bits.
The generated layout is uncomputed before readout. -/
namespace OwfCommit.GeneratedSimulator
open ClassicalInteraction GuessCircuitCost Matrix SimulatorCost VerifiedSimulation
open HamiltonianProtocol RewindCircuit SequentialSoundness VerifierSimulation
open SZKApproximateSimulator SZKApproximateRepeats
open scoped Classical ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 750000

variable {A : NativePrograms} {G : GateSet} {P : BitProtocol} (B : Backend A G P)

/-- Two addressed flag phases, or a flag phase and a reversible workspace
comparison. These conditions refer to bit values on the encoded basis. -/
inductive Phases {d q : ℕ} (C : Circuit d) (E : Rect (d*C.workspace) (2^q)) :
    FiniteFlagPhase.WireWord q → FiniteFlagPhase.WireWord q → Prop where
  | carried (m z : Fin q)
      (matchCarried : FiniteFlagPhase.Carries E (fun i => (FiniteGateSet.basis q).symm i m) C.matchFlag)
      (blankCarried : FiniteFlagPhase.Carries E (fun i => (FiniteGateSet.basis q).symm i z)
        (RewindFlags.zeroSelector C)) :
      Phases C E (FiniteFlagPhase.mark m) (FiniteFlagPhase.mark z)
  | compare (m flag spare : Fin q) (controls : List (Fin q)) (distinct : (flag::spare::controls).Nodup)
      (matchCarried : FiniteFlagPhase.Carries E (fun i => (FiniteGateSet.basis q).symm i m) C.matchFlag)
      (clean : ∀ i j, E i j ≠ 0 → (FiniteGateSet.basis q).symm i flag = false)
      (blankCarried : FiniteFlagPhase.Carries E (fun i => controls.all (fun k => !(FiniteGateSet.basis q).symm i k))
        (RewindFlags.zeroSelector C)) :
      Phases C E (FiniteFlagPhase.mark m) (FiniteFlagPhase.zeroWorkspace controls flag spare distinct)

theorem Phases.flags {d q : ℕ} {C : Circuit d} {E : Rect (d*C.workspace) (2^q)} {M Z}
    (h : Phases C E M Z) : RewindFlags.Flags C E M Z := by
  cases h with
  | carried m z hm hz =>
    constructor
    · rw [RewindFlags.match_projector]
      exact FiniteFlagPhase.mark_intertwines m E _ hm
    · rw [RewindFlags.zero_projector]
      exact FiniteFlagPhase.mark_intertwines z E _ hz
  | compare m flag spare cs distinct hm hc hz =>
    exact RewindFlags.Flags.ofLayout C E m flag spare cs distinct hm hc hz

structure Implementation where
  compiler : A.Verifier → RoundGenerator.Compiler
  layout : ∀ V, GeneratedLayout.Layout (compiler V)
  fits : ∀ V J, dimension B V J ≤ 2^((compiler V).result J).block.qubits
  phases : ∀ V J, let b := ((compiler V).result J).block
    Phases (idealCircuit B V J) ((layout V).inclusion J (fits V J)) b.matchPhase b.zeroPhase
  forward : ∀ V J, RewindSubspaceError.error ((layout V).inclusion J (fits V J))
    ((compiler V).result J).block.forward (B.code V J).dilation ≤ (1/2 : ℝ)^J.n / 6

namespace Implementation
variable {B} (S : Implementation B)

def roundAt (V : A.Verifier) (J : Round) : Instrument Unit J.d :=
  PaddedSimulatorRound.instrument (G := FiniteGateSet.gates) (idealCircuit B V J)
    (QubitSubspace.inclusion (S.fits V J)) (QubitSubspace.gram _)
    ((S.layout V).word J)

theorem round_gap (V : A.Verifier) (J : Round) :
    RoundGap (idealCircuit B V J).instrument (S.roundAt V J) ((1/2 : ℝ)^J.n) := by
  let inc := QubitSubspace.inclusion (S.fits V J)
  let L := S.layout V
  let b := ((S.compiler V).result J).block
  have body := (S.phases V J).flags.rewind_error (B.code V J) (RoundGenerator.emit b) rfl rfl
  have whole := L.word_error J (S.fits V J) (B.code V J).word
  rw [RoundGenerator.assembled_eq] at whole
  have error := whole.trans body
  have budget := S.forward V J
  have total : 2 * (3 * RewindSubspaceError.error (L.inclusion J (S.fits V J)) b.forward (B.code V J).dilation) ≤
      (1/2 : ℝ)^J.n := by change _ ≤ (1/2 : ℝ)^J.n / 6 at budget; linarith only [budget]
  intro r ρ T hp tr ht hc
  exact (PaddedSimulatorRound.effect_gap_word (G := FiniteGateSet.gates) (idealCircuit B V J) inc
    (QubitSubspace.gram _) (L.word J) (B.code V J) error r ρ T hp tr ht hc).trans total

def rounds : RoundFamily A := fun V Q n h graph d i =>
  if Q = P then S.roundAt V ⟨n,h,graph,d,i⟩ else SequentialVerifier.identity d

theorem guarantee : Guarantee A B.faithfulDilation S.rounds P := by
  intro V c l
  refine ⟨fun n => (1/2 : ℝ)^n,
    half_pow_negligible_linear (rounds := id) (Filter.Eventually.of_forall fun _ => le_rfl),?_⟩
  intro n X size i
  simpa only [rounds,ite_true,idealCircuit] using (S.round_gap V ⟨n,X.vertices,X.graph,X.privateDim,i⟩)

def time (V : A.Verifier) (J : Round) : ℕ :=
  B.overhead V J + RoundGenerator.charge J ((S.compiler V).result J) + (S.layout V).charge J

def clock (V : A.Verifier) (n h : ℕ) (graph : Graph h) (d : ℕ) : ℕ :=
  ∑ i : Fin (logSquaredRounds n), S.time V ⟨n,h,graph,d,i⟩

open private OwfCommit.GuessCircuitCost.PolynomialOn OwfCommit.GuessCircuitCost.PolynomialOn.mono
  OwfCommit.GuessCircuitCost.PolynomialOn.add OwfCommit.GuessCircuitCost.Backend.costBound from OwfCommit.Binding.GuessCircuitCost

theorem polynomial : SimulatorCost.Polynomial id S.clock := by
  intro V
  have pos (J : Round) : 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]
  have overheadPoly : OwfCommit.GuessCircuitCost.PolynomialOn Round.size (B.overhead V) :=
    OwfCommit.GuessCircuitCost.PolynomialOn.mono (OwfCommit.GuessCircuitCost.Backend.costBound B V)
      (fun J => by omega)
  obtain ⟨a,k,bound⟩ := OwfCommit.GuessCircuitCost.PolynomialOn.add pos
    (OwfCommit.GuessCircuitCost.PolynomialOn.add pos overheadPoly (S.compiler V).polynomial) (S.layout V).polynomial
  refine ⟨a,2+k,fun n h graph d => ?_⟩
  let t := size n h d
  have hrounds : logSquaredRounds n ≤ t^2 := (logSquaredRounds_le n).trans
    (Nat.pow_le_pow_left (show n+1 ≤ t by dsimp [t,size]; omega) _)
  calc
    S.clock V n h graph d ≤ ∑ _i : Fin (logSquaredRounds n), a*t^k := by
      exact Finset.sum_le_sum (fun i _ => bound ⟨n,h,graph,d,i⟩)
    _ = logSquaredRounds n * (a*t^k) := by simp
    _ ≤ t^2 * (a*t^k) := Nat.mul_le_mul_right _ hrounds
    _ = _ := by change t^2 * (a*t^k) = a*t^(2+k); rw [pow_add]; ring

theorem sourceClock_polynomial {K R} (D : ArgumentReduction.WitnessPreservingReduction K R) :
    SourceSimulator.Polynomial id (SourceSimulator.registerClock D S.clock).time :=
  (SourceSimulator.registerClock D S.clock).polynomial S.polynomial

end Implementation
end
end OwfCommit.GeneratedSimulator
