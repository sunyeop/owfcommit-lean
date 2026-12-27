import OwfCommit.Circuits.Adaptive.CapacityRound
import OwfCommit.Circuits.Ancillas.Views

/-!
# A public capacity for verifiers using temporary registers

The bound uses the source reader's clock for the reply alphabet.
All monitors share one expansion of the measured source interaction,
including aborts. Neither the private state nor the size of its reference
is needed to choose the capacity.
-/

namespace OwfCommit.FreshAncilla

open ArgumentReduction ClassicalInteraction GuessCircuitCost MatrixGuess VerifiedSimulation
open HamiltonianProtocol SequentialSoundness RelationExecution
open TranscriptBridge (Update watch observed observed_round lifted)
open TranscriptBuffer (Capacity Within)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Guard)
open WordAlgorithmGrowth (Poly const)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open TargetReductionEndpoint (code)
open private OwfCommit.TranscriptBuffer.total_poly from OwfCommit.Transcripts.Encoding.Capacity

noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

namespace Log

open AdaptiveVerifier.Log (honest roundBudget)

variable (A : Family) {P : BitProtocol} (E : Protocol P) {U : ℕ → ℕ}

def budget (U : ℕ → ℕ) (J : Round) := roundBudget A.verifier J E (U J.n)

theorem budget_poly (p : Poly id U) : Poly Round.size (budget A E U) := by
  have F := RoundInputCodeInput.roomFor
  have n := WordAlgorithmJoin.size F RoundInputCodeInput.parameter
  have v := WordAlgorithmJoin.size F RoundInputCodeInput.vertices
  have e := WordAlgorithmJoin.size F (VerifierQueryBinary.count F RoundInputCodeInput.vertices)
  have sender := (E.scale.sender.restrict Round.n).raise n
  have rounds := (E.scale.rounds.restrict Round.n).raise n
  have u := (p.restrict Round.n).raise n
  have a := A.cap_poly.restrict Round.size
  have t := VerifierQuerySize.tracePoly u a rounds
  have one := const Round.size 1
  have two := const Round.size 2
  have ten := const Round.size 10
  have op := (((n.add (two.mul t)).add (two.mul sender)).add (const _ 4)).fuel E.code.opening
  have ans := (one.add (v.pow 2)).add (e.mul ((two.mul op).add two))
  have ex := ten.add (two.mul ((e.add u).add a))
  exact (e.mul (rounds.mul ex)).add (ten.add (ten.add (two.mul ans)))

theorem observed_path (J : Round) (guard : Guard P J.n (U J.n))
    (C : Cycle J.h) (valid : IsCycle C) (inside : Contains J.graph C) :
    Within (d := J.d) (fun m δ =>
      SampledHonest.realRound (TranscriptBridge.programs programs) (observed programs A J.d δ)
        P J.n J.h J.graph C (J.d*m) J.i) () (budget A E U J) := by
  have eq : (fun m δ =>
      SampledHonest.realRound (TranscriptBridge.programs programs) (observed programs A J.d δ)
        P J.n J.h J.graph C (J.d*m) J.i) =
      (fun (m : ℕ) (δ : Update m) =>
        ((TranscriptBridge.watch δ (A.verifier.wire P J)).replies J.graph).sampledHonestInstrument
          J.graph C valid inside) := by
    funext m δ
    unfold SampledHonest.realRound
    rw [dite_eq_left ⟨valid,inside⟩,observed_round]
    rfl
  rw [eq]
  exact honest A.verifier J E (U J.n) guard C valid inside

theorem repeated_paths (guard : ∀ n, Guard P n (U n)) {c k : ℕ}
    (each : ∀ J, budget A E U J ≤ c*(J.size+1)^k)
    (n h d : ℕ) (G : Graph h) (C : Cycle h) (valid : IsCycle C) (inside : Contains G C) :
    Within (d := d) (fun m δ =>
      TranscriptBridge.real (TranscriptBridge.programs programs)
        (observed programs A d δ) P n h G C (d*m)) ()
      (logSquaredRounds n * (c*(SimulatorCost.size n h d+1)^k)) := by
  let I : Fin (logSquaredRounds n) → TranscriptBridge.Family Unit d := fun i m δ =>
    SampledHonest.realRound (TranscriptBridge.programs programs)
      (observed programs A d δ) P n h G C (d*m) i
  have step (i : Fin (logSquaredRounds n)) :
      Within (I i) () (c*(SimulatorCost.size n h d+1)^k) := by
    let J : Round := ⟨n,h,G,d,i⟩
    exact (observed_path A E (U := U) J (guard n) C valid inside).mono (each J)
  have all := Within.rounds step (List.finRange _)
  rw [List.length_finRange] at all
  simp only [TranscriptBridge.real,List.ofFn_eq_map]
  exact all

include E in
/-- A single bound works for every valid cycle of the public graph,
even before choosing a true sample, auxiliary state or reference. -/
theorem polynomial_paths (p : Poly id U) (guard : ∀ n, Guard P n (U n)) :
    ∃ a l : ℕ, ∀ n x d (C : Cycle (D.target n x).vertices),
      IsCycle C → Contains (D.target n x).graph C →
      let extended := d * StatementRegister.width x
      Within (d := extended) (fun m δ =>
        TranscriptBridge.real (TranscriptBridge.programs programs)
          (observed programs A extended δ) P n (D.target n x).vertices (D.target n x).graph
          C (extended*m)) () (a*(SourceSimulator.inputSize n x d+1)^l) := by
  obtain ⟨c,k,each⟩ := budget_poly A E p
  obtain ⟨a,l,fit⟩ := OwfCommit.TranscriptBuffer.total_poly D c k
  refine ⟨a,l,fun n x d C valid inside => ?_⟩
  exact (repeated_paths A E guard each n _ _ _ C valid inside).mono (fit (n,x,d))

include E in
theorem capacity_of_guard (p : Poly id U) (guard : ∀ n, Guard P n (U n)) :
    Capacity D programs P := by
  intro V
  obtain ⟨a,l,fit⟩ := polynomial_paths D V E p guard
  refine ⟨a,l,fun n X => ?_⟩
  let Y := lifted D programs V n X
  exact fit n X.statement X.privateDim Y.witness Y.validCycle Y.containsCycle

end Log

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem capacity (h : Secure f) : Capacity D programs (protocol h) := by
  obtain ⟨U,p,g⟩ := RoundScheduleTraffic.guard
    (normalized h).secure (code h) (normalized h).code
  have E := HonestImplementationEndpoint.machine
    (normalized h).secure (code h) (normalized h).code
  exact Log.capacity_of_guard D E p g

end
end OwfCommit.FreshAncilla
