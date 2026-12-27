import OwfCommit.Transcripts.Encoding.Trial
import OwfCommit.Transcripts.Encoding.Replay

/-!
# A polynomial transcript capacity for the input-sized public verifier interfaces

The allowance covers every repetition and every normalized true sample.
It depends only on the input size and the fixed verifier. In particular,
the public witness reduction, temporary statement register and bounded
permutation sampling are all part of the measured experiment.
-/
namespace OwfCommit.TranscriptBuffer
open ClassicalInteraction GuessCircuitCost MatrixGuess VerifiedSimulation
open HamiltonianProtocol SequentialSoundness TranscriptBridge
open RelationExecution ArgumentReduction
open CircuitModel (Interface)
open InputSizedVerifier (native reclock observer_fuel)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth
noncomputable section
set_option maxHeartbeats 590000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

/-- This identifies the *wire logic*, before the monitor is inserted.
The round channel alone would not suffice to transfer a transcript. -/
structure Presentation (N : NativePrograms) (A : N.Verifier) where
  atRound : Round → Interface
  polynomial : Poly Round.size (fun J => (atRound J).cap J.n)
  wire : ∀ P (J : Round), N.round A P J.n J.h J.graph J.d J.i = (atRound J).wire P J

def nativePresentation (A : native.Verifier) : Presentation native A where
  atRound J := CircuitModel.machine (reclock A J.size)
  polynomial := by
    change Poly Round.size (fun J => AdaptiveVerifierProgram.bound (reclock A J.size) J.n)
    simp only [AdaptiveVerifierProgram.bound,observer_fuel]
    exact (self _).fuel _
  wire P J := (CircuitModel.machine_wire (reclock A J.size) P J).symm

variable {P : BitProtocol} (E : Protocol P) {N : NativePrograms} {A : N.Verifier}
  (S : Presentation N A) {U : ℕ → ℕ}

def roundCost (U : ℕ → ℕ) (J : Round) :=
  Trial.cost (S.atRound J) J E (U J.n)

theorem round_poly (p : Poly id U) : Poly Round.size (roundCost E S U) := by
  have F := RoundInputCodeInput.roomFor
  have n := WordAlgorithmJoin.size F RoundInputCodeInput.parameter
  have v := WordAlgorithmJoin.size F RoundInputCodeInput.vertices
  have e := WordAlgorithmJoin.size F (VerifierQueryBinary.count F RoundInputCodeInput.vertices)
  have sender := (E.scale.sender.restrict Round.n).raise n
  have rounds := (E.scale.rounds.restrict Round.n).raise n
  have u := (p.restrict Round.n).raise n
  have a := S.polynomial
  have t := VerifierQuerySize.tracePoly u a rounds
  have one := const Round.size 1
  have two := const Round.size 2
  have ten := const Round.size 10
  have op := (((n.add (two.mul t)).add (two.mul sender)).add (const _ 4)).fuel E.code.opening
  have ans := (one.add (v.pow 2)).add (e.mul ((two.mul op).add two))
  have ex := ten.add (two.mul ((e.add u).add a))
  exact (e.mul (rounds.mul ex)).add (ten.add (ten.add (two.mul ans)))

include S in
theorem one_round (J : Round) (guard : Guard P J.n (U J.n))
    (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Within (d := J.d) (fun m δ =>
      SampledHonest.realRound (programs N) (observed N A J.d δ)
        P J.n J.h J.graph C (J.d*m) J.i) () (roundCost E S U J) := by
  have eq : (fun m δ =>
      SampledHonest.realRound (programs N) (observed N A J.d δ)
        P J.n J.h J.graph C (J.d*m) J.i) =
      (fun (m : ℕ) (δ : Update m) =>
        ((watch δ (N.round A P J.n J.h J.graph J.d J.i)).replies J.graph).sampledHonestInstrument
          J.graph C valid inside) := by
    funext m δ
    unfold SampledHonest.realRound
    rw [dite_eq_left ⟨valid,inside⟩,observed_round]
  rw [eq]
  rw [S.wire P J]
  exact Trial.honest (S.atRound J) J E (U J.n) guard C valid inside

theorem repeated (guard : ∀ n, Guard P n (U n)) {c k : ℕ}
    (each : ∀ J, roundCost E S U J ≤ c*(J.size+1)^k)
    (n h d : ℕ) (G : Graph h) (C : Cycle h) (valid : IsCycle C) (inside : Contains G C) :
    Within (d := d) (fun m δ =>
      TranscriptBridge.real (programs N) (observed N A d δ) P n h G C (d*m)) ()
      (logSquaredRounds n * (c*(SimulatorCost.size n h d+1)^k)) := by
  let I : Fin (logSquaredRounds n) → Family Unit d := fun i m δ =>
    SampledHonest.realRound (programs N) (observed N A d δ) P n h G C (d*m) i
  have step (i : Fin (logSquaredRounds n)) :
      Within (I i) () (c*(SimulatorCost.size n h d+1)^k) := by
    let J : Round := ⟨n,h,G,d,i⟩
    exact (one_round E S (U := U) J (guard n) C valid inside).mono (each J)
  have all := Within.rounds step (List.finRange _)
  rw [List.length_finRange] at all
  simp only [TranscriptBridge.real,List.ofFn_eq_map]
  exact all

variable {K R} (D : WitnessPreservingReduction K R)

/-- Width of the simulation input, including the prepared statement and
the designated private input. The reference dimension is absent. -/
def graphSize (n : ℕ) (x : Message) (d : ℕ) :=
  SimulatorCost.size n (D.target n x).vertices (d * StatementRegister.width x)

private abbrev Job := ℕ × Message × ℕ
private def size (z : Job) := SourceSimulator.inputSize z.1 z.2.1 z.2.2

private theorem total_poly (c k : ℕ) : Poly size (fun z : Job =>
    logSquaredRounds z.1 * (c * (graphSize D z.1 z.2.1 z.2.2 + 1)^k)) := by
  have n : Poly size (fun z => z.1) := (self size).mono (by
    intro z; dsimp [size,SourceSimulator.inputSize]; omega)
  have w : Poly size (fun z => z.2.1.length) := (self size).mono (by
    intro z; dsimp [size,SourceSimulator.inputSize]; omega)
  have d : Poly size (fun z => Nat.clog 2 z.2.2) := (self size).mono (by
    intro z; dsimp [size,SourceSimulator.inputSize]; omega)
  have one := const size 1
  obtain ⟨a,l,le⟩ := D.vertexBound
  have v : Poly size (fun z => (D.target z.1 z.2.1).vertices) :=
    ((const size a).mul (((n.add w).add one).pow l)).mono fun z => le z.1 z.2.1
  have priv : Poly size (fun z => Nat.clog 2 (z.2.2 * StatementRegister.width z.2.1)) :=
    ((d.add ((const size 2).mul w)).add one).mono fun z =>
      StatementRegister.padded_clog_le z.2.1 z.2.2
  have g := (((n.add v).add priv).add one).add one
  have rounds : Poly size (fun z => logSquaredRounds z.1) :=
    ((n.add one).pow 2).mono fun z => logSquaredRounds_le z.1
  exact rounds.mul ((const size c).mul (g.pow k))

/-- A fixed monomial upper bound suffices for all true statements,
witnesses, inputs, outcomes and reference dimensions of this verifier. -/
def Capacity (N : NativePrograms) (P : BitProtocol) : Prop :=
  ∀ V : N.Verifier, ∃ c k : ℕ, ∀ n (X : TrueSample R),
    Bounded D N V P n X (c*(SourceSimulator.inputSize n X.statement X.privateDim+1)^k)

include E in
theorem capacity_of_presentations (family : ∀ V : N.Verifier, Presentation N V)
    (p : Poly id U) (guard : ∀ n, Guard P n (U n)) : Capacity D N P := by
  intro V
  obtain ⟨c,k,each⟩ := round_poly E (family V) p
  obtain ⟨a,l,fit⟩ := total_poly D c k
  refine ⟨a,l,?_⟩
  intro n X
  let Y := lifted D N V n X
  exact (repeated E (family V) guard each n Y.vertices Y.privateDim Y.graph Y.witness
    Y.validCycle Y.containsCycle).mono (fit (n,X.statement,X.privateDim))

include E in
theorem capacity (p : Poly id U) (guard : ∀ n, Guard P n (U n)) : Capacity D native P :=
  capacity_of_presentations E D nativePresentation p guard

end
end OwfCommit.TranscriptBuffer
