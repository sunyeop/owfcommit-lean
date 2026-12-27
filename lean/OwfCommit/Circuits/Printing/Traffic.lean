import OwfCommit.Circuits.Printing.Original

/-!
# Choosing one packet limit for all interactions of the protocol

The size check in the circuit verifier is invisible on an entire sampled
round, even to an online classical observer with an arbitrary starting
joint operator. The original finite verifier is used without modification.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol VerifiedSimulation
open CircuitModel (machine Network)
open FrontierCircuit (Device)
open SharedOpeningProgram (Hardware)
open AdaptiveVerifier (limit)
open TranscriptBridge (Update observed_round)
open TranscriptBridge.Terminal.Reach (budget)
open RoundScheduleTraffic (Guard)
open HonestImplementationTiming (Protocol)
open WordAlgorithmGrowth (Poly)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 3200
open scoped Classical

local notation "B" => CircuitAlphabet.programs

theorem packets (N : Hardware) {c k u : ℕ} {P : BitProtocol}
    (E : Protocol P) (J : Round) (guard : Guard P J.n u)
    (le : budget ((machine N).retime J.size) J E u ≤ limit c k J.size)
    (C : Cycle J.h) {m : ℕ} (δ : Update m) :
    SampledHonest.realRound (TranscriptBridge.programs B)
      (TranscriptBridge.observed B (guarded N c k).denote J.d δ) P J.n J.h J.graph C (J.d*m) J.i =
    SampledHonest.realRound (TranscriptBridge.programs B)
      (TranscriptBridge.observed B (machine N) J.d δ) P J.n J.h J.graph C (J.d*m) J.i := by
  let A := guarded N c k
  have eq : A.logic.denote = machine N := Network.hardware_eq N
  have length : budget (A.logic.denote.retime J.size) J E u ≤ A.limit J.size := by
    rw [eq]
    exact le
  unfold SampledHonest.realRound
  rw [observed_round,observed_round]
  split
  · rename_i valid
    have s := FreshAncilla.Reach.sampled A J E guard length δ C valid.1 valid.2
    rw [eq] at s
    exact s.symm
  · rfl

theorem traffic_for (N : Hardware) (f : Form)
    (print : ∀ c k, ∃ V : Verifier, V.coefficient = c ∧ V.degree = k ∧
      V.form = f ∧ V.Implements N) {P : BitProtocol} (E : Protocol P)
    {U : ℕ → ℕ} (p : Poly id U) (g : ∀ n, Guard P n (U n)) :
    ∃ V : Verifier, V.form = f ∧ V.Implements N ∧ V.Sessions P N := by
  let D := Device.ofNetwork (Network.ofHardware N)
  obtain ⟨c,k,b⟩ := TranscriptCircuit.choose_room E (.device D) p
  obtain ⟨V,a,l,t,h⟩ := print c k
  refine ⟨V,t,h,?_⟩
  intro J C m δ
  have le : budget ((machine N).retime J.size) J E (U J.n) ≤ limit V.coefficient V.degree J.size := by
    rw [a,l,← Device.hardware N]
    exact (b J).1
  rw [← original,← packets N E J (g J.n) le]
  intro r ρ
  exact CircuitContinuation.Watch.realRound h.matching δ P J C ρ

theorem traffic (N : Hardware) {P : BitProtocol} (E : Protocol P)
    {U : ℕ → ℕ} (p : Poly id U) (g : ∀ n, Guard P n (U n)) :
    ∃ V : Verifier, V.form = .framed ∧ V.Implements N ∧ V.Sessions P N :=
  traffic_for N .framed (framed_of_program N) E p g

theorem reachable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (N : Hardware) :
    ∃ V : Verifier, V.form = .framed ∧ V.Implements N ∧ V.Sessions (protocol hf) N := by
  obtain ⟨U,p,g⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  exact traffic N
    (HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code) p g

theorem at_clock {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (N : Hardware) :
    ∃ V : Verifier, V.form = .padded ∧ V.Implements N ∧ V.Sessions (protocol hf) N := by
  obtain ⟨U,p,g⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  exact traffic_for N .padded (padded_of_program N)
    (HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code) p g

end
end OwfCommit.PrintedCircuit.Static.Verifier
