import OwfCommit.CircuitTheorems

/-!
# Supported graph prefixes with the same source and all measurement bits
-/
namespace OwfCommit.FullReadoutSoundnessChecks

open ArgumentReduction RelationExecution
open PrintedCircuit.Static.Window
open PrintedCircuit.Static (Panel Origin)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open MachineNP (IsNP)
open CircuitModel (Strategy graphStrategy falseExperiment)
open CircuitAdaptiveGraph (paths)
open CircuitFreshGraph.Prover (history Record)
open SharedOpeningProgram (Program)
open WordAlgorithmGrowth (Poly)
open SequentialSoundness (logSquaredRounds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)
  {R : Relation} {K : ReductionModel} (D : WitnessPreservingReduction K R) (A : Station R)

local notation "P" => protocol h.secure

example (n : ℕ) (z : FalseSample R) (mem : z ∈ (A.full.generate n).support) :
    z.prover.dim = 2^A.first.data n ∧ ¬ HasWitness R z.statement :=
  ⟨A.full_memory n z mem,z.falseInstance⟩

example (M : Program R) : ∃ B : Station R,
    B.first.experiment = Origin.finite M.toHardware ∧ SameGames B.full (graphStrategy R M) := by
  obtain ⟨B,_,e,s⟩ := Station.full_reader_of_finite M
  exact ⟨B,e,s⟩

example : ∃ M : Program R,
    A.full.generate = (graphStrategy R M).generate ∧
    (∀ n z, z ∈ (A.full.generate n).support → ∀ k, k ≤ logSquaredRounds n →
      paths D P A.full n z k = paths D P (graphStrategy R M) n z k) ∧
      falseExperiment D P A.full = falseExperiment D P (graphStrategy R M) := by
  obtain ⟨M,s⟩ := (CircuitTheorems.commitments_and_zk h).full.original R D A
  exact ⟨M,s.generated,s.path,s.experiment⟩

example (C : Strategy R) : (∃ M : Program R, SamePlay D P (graphStrategy R M) C) ↔
    ∃ B : Station R, SamePlay D P B.full C :=
  (CircuitTheorems.commitments_and_zk h).full.histories R D C

example (C : Strategy R) (s : SamePlay D P A.full C)
    (n k : ℕ) (hk : k ≤ logSquaredRounds n) :
    history D P A.full n k = history D P C n k := s.history n k hk

example (n : ℕ) : (Station.Full.trace A D P n).law.map (fun z => z.1.2) =
    (fullGames R).experiment D P A n := Station.Full.result A D P n

example (n : ℕ) (z : Record R) (e : z ∈ (Station.Full.trace A D P n).law.support) :
    z.2.length ≤ 1 + CircuitInteractionCost.Graph.calls P n
      (D.target n z.1.1.statement).vertices :=
  Station.Full.actual_count A D P n z e

example (B : Panel A.first.circuit) (G : Panel A.later.circuit)
    (n : ℕ) (z : Record R) (e : z ∈ (Station.Full.trace A D P n).law.support)
    (us : List ℕ) (g : List.Forall₂ (A.FullCharge B G n) z.2 us) :
    K.graphTime D.program n z.1.1.statement + us.sum ≤ A.fullBudget B G D P n :=
  A.full_worst B G D P n z e us g

example (B : Panel A.first.circuit) (G : Panel A.later.circuit) :
    Poly id (A.fullBudget B G D P) :=
  A.fullBudget_poly B G D P (CircuitTheorems.commitments_and_zk h).full.rounds

example (r : IsNP R) : ∃ D : UniformDirectedCompiler.Compiler R,
    ∀ B : Station R, Negligible (fun n =>
      (fullGames R).experiment D.toBinary.toReduction P B n true) := by
  obtain ⟨_,_,_,a⟩ := (CircuitTheorems.commitments_and_zk h).precomputed_verifier_and_both_readers
  obtain ⟨D,_,_,_,_,b,_,_⟩ := a R r
  exact ⟨D,b.games_secure.sound⟩

example (r : IsNP R) : ∃ (H : TranscriptBuffer.Processor)
    (T : TranscriptCircuit.Simulator H) (D : UniformDirectedCompiler.Compiler R),
    CircuitTheorems.PrecomputedVerifierSecurity D T.reader P ∧ CircuitTheorems.SecurityForBothReaders D P := by
  obtain ⟨H,T,_,a⟩ := (CircuitTheorems.commitments_and_zk h).precomputed_verifier_and_both_readers
  obtain ⟨D,_,s⟩ := a R r
  exact ⟨H,T,D,s⟩

end OwfCommit.FullReadoutSoundnessChecks
