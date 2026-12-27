import OwfCommit.Circuits.Turing.TMReverseSecurityViews

/-!
# A separate event log for the physical generator model

The compact presentation copies the actual round logic along the
generator translation. Its wire semantics is exactly that of the
multitape-generated verifier. This lets us reuse the existing full
log and the same physical simulation algorithm, including the original
prediction condition for extracting a field from the simulator.
-/
namespace OwfCommit.CircuitTMReverse.ArrayNetwork

open ArgumentReduction RelationExecution ClassicalInteraction VerifiedSimulation
open CircuitModel (Network)
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open CircuitSimulator (Implementation Algorithm)
open CompactVerifier (Programs)
open TranscriptBridge (Logs CircuitLogs fullViews logFor full_simulated compact_marginal replay)
open OutputChannel (discard)
open CompiledViews (withReference)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {Hs Ms : ℕ → Type} (F : ∀ n, CompactReceiver.Codec (Hs n))
  (L : ∀ n, CompactReceiver.Incoming (Hs n) (Ms n))
  (S : RoundFamily native) (P : BitProtocol) (q : ArrayNetwork → Hardware)

def compact : Programs Hs Ms where
  Verifier := ArrayNetwork
  round A := (Network.compact F L).round A.toNetwork

theorem wire : (compact F L).toWire F L = programs := by
  simp only [compact,Programs.toWire,Network.compact,Programs.ofWire,
    CompactVerifier.WireLogic.toWire_ofWire,Network.programs,programs,denote_toNetwork]

theorem full_marginal (A : ArrayNetwork) (n : ℕ) (X : TrueSample R) :
    (withReference (discard X.privateDim (logFor programs A P n D X).width)
      X.referenceDim).apply ((fullViews programs A P n D X).state false) =
    ((views D S q).views P A (q A) n X).state false :=
  TranscriptBridge.full_marginal programs A P n D X

def Logged : Prop :=
  Logs D F L (compact F L) (fun A => S (q A)) P ∧
    ∃ alg : ArrayNetwork → Algorithm, Implementation D (views D S q) P q alg ∧
      CircuitSimulator.SecureWith D (views D S q) P alg ∧
      CircuitLogs D F L (compact F L) (fun A => S (q A)) P alg

variable {P} {s : Network → Hardware}

private theorem table_reindex (A : ArrayNetwork) (n : ℕ) (X : TrueSample R) :
    logFor ((compact F L).toWire F L) A P n D X =
      logFor ((Network.compact F L).toWire F L) A.toNetwork P n D X := by
  rfl

private theorem source_reindex (A : ArrayNetwork) (n : ℕ) (X : TrueSample R)
    {m : ℕ} (δ : TranscriptBridge.Update m) (a : Fin m) :
    TranscriptBridge.sourceViews D ((compact F L).toWire F L) A P n X δ a =
      TranscriptBridge.sourceViews D ((Network.compact F L).toWire F L)
        A.toNetwork P n X δ a := by
  rfl

theorem full_reindex (A : ArrayNetwork) (n : ℕ) (X : TrueSample R) :
    fullViews ((compact F L).toWire F L) A P n D X =
      fullViews ((Network.compact F L).toWire F L) A.toNetwork P n D X := by
  unfold fullViews
  rw [table_reindex]
  exact source_reindex D F L A n X _ _

theorem transport_logs
    (old : Logs D F L (Network.compact F L) (fun N => S (s N)) P) :
    Logs D F L (compact F L) (fun A => S (select s A)) P := by
  refine {
    statistical := ?_
    simulated := fun A n X => full_simulated ((compact F L).toWire F L) A P n D X
    marginal := fun A n X =>
      compact_marginal D F L (compact F L) (fun A => S (select s A)) P A n X
        (logFor ((compact F L).toWire F L) A P n D X).update
        (logFor ((compact F L).toWire F L) A P n D X).initial
    replay := fun A n X => replay ((compact F L).toWire F L) A P n D X
    retained := fun A => old.retained (toNetwork A)
    approximate := fun A => old.approximate (toNetwork A) }
  intro c k
  obtain ⟨ε,small,h⟩ := old.statistical c k
  refine ⟨ε,small,fun A n X len => ?_⟩
  rw [full_reindex]
  exact h (toNetwork A) n X len

theorem transport_circuit_logs {alg : Network → Algorithm}
    (old : CircuitLogs D F L (Network.compact F L) (fun N => S (s N)) P alg) :
    CircuitLogs D F L (compact F L) (fun A => S (select s A)) P (alg ∘ toNetwork) :=
  ⟨⟨fun A => old.1.joint (toNetwork A),fun A => old.1.time (toNetwork A)⟩,
    fun A => old.2 (toNetwork A)⟩

theorem logged (old : Network.Logged D F L S P s) : Logged D F L S P (select s) := by
  obtain ⟨log,alg,impl,bound,record⟩ := old
  have translated := implementation D S impl
  have zk : SourceSimulator.SecureWith (R := R) (views D S (select s)) P (select s) := by
    intro A c k
    obtain ⟨ε,small,h⟩ := bound (toNetwork A) c k
    refine ⟨ε,small,fun n X len => ?_⟩
    rw [joint_network D S P (select s) s,show select s A = s (toNetwork A) from rfl,
      ← impl.distance]
    exact (h n X len).1
  exact ⟨transport_logs D F L S log,alg ∘ toNetwork,translated,translated.secure zk,
    transport_circuit_logs D F L S record⟩

end
end OwfCommit.CircuitTMReverse.ArrayNetwork
