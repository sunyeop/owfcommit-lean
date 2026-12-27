import OwfCommit.CircuitTheorems

/-! # Input-sized verifiers and complete monitored sessions -/
namespace OwfCommit.MonitoredSessionsChecks

open ArgumentReduction RelationExecution ClassicalInteraction HamiltonianProtocol
open PrintedCircuit.Static (Verifier Machine Panel)
open PrintedCircuit.Static.Verifier (RoundLaw law nativeActual)
open CircuitTheorems (Argument FiniteVerifierSecurity)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open CircuitModel (SameChannel machine)
open InputSizedVerifier (native)
open TranscriptBridge (real Event Update sourceReal)
open SharedOpeningProgram (Hardware)
open UniformDirectedCompiler (Compiler)
open TranscriptBuffer (Processor)
open TranscriptCircuit (SlotsDecoder)
open RoundScheduleTraffic (Guard)
open MachineNP (IsNP)
open WordAlgorithmGrowth (Poly)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3300

local notation "A" => CircuitContinuation.programs

variable {P : BitProtocol} {N : Hardware} {V : Verifier} {R : Relation}
    {H : Processor} (D : Compiler R) (L : SlotsDecoder H)

example (V : Verifier) : ∃ N : Hardware,
    CircuitContinuation.Matches V.port (machine N) ∧ ∀ P, V.Sessions P N :=
  V.unguarded

example (E : HonestImplementationTiming.Protocol P) {U : ℕ → ℕ}
    (p : Poly id U) (g : ∀ n, Guard P n (U n)) (T : RoundLaw) :
    (∃ M : Hardware, law P native M = T) ↔ ∃ B : Verifier, law P A B.port = T :=
  Verifier.class_iff E p g T

example (e : V.Sessions P N) (n h d : ℕ) (G : Graph h) (C : Cycle h) :
    SameChannel (real A V.port P n h G C d) (real native N P n h G C d) :=
  e.repeated n h G C d

example (e : V.Sessions P N) (n : ℕ) (X : TrueSample R) {m : ℕ} (δ : Update m) (a : Fin m) :
    sourceReal D.toBinary.toReduction A V.port P n X δ a =
      sourceReal D.toBinary.toReduction native N P n X δ a :=
  e.monitor D n X δ a

example (e : V.Sessions P N) (n : ℕ) (X : TrueSample R) {m : ℕ} (g : List Event → Fin m) :
    PrintedCircuit.Static.actual D V P n X g = nativeActual D P N n X g :=
  e.actual_eq D n X g

example (a : Argument D L P) (N : Hardware) (t : Verifier.Agreement P) :
    ∃ (V : Verifier) (M : Machine), V.Sessions P N ∧ V.Shared D L P M := by
  obtain ⟨V,_,_,e,_,M,b,_⟩ := a.finite_verifier t N
  exact ⟨V,M,e,b⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

example (T : RoundLaw) :
    (∃ M : Hardware, law (protocol h.secure) native M = T) ↔
      ∃ V : Verifier, law (protocol h.secure) A V.port = T :=
  (CircuitTheorems.commitments_and_zk h).sessions.laws T

example (N : Hardware) :
    ∃ V : Verifier, V.form = .framed ∧ V.Implements N ∧ V.Sessions (protocol h.secure) N :=
  (CircuitTheorems.commitments_and_zk h).sessions.from_finite N

example (r : IsNP R) :
    ∃ (U : Processor) (L : SlotsDecoder U) (D : Compiler R),
      Argument D L (protocol h.secure) ∧ FiniteVerifierSecurity D L (protocol h.secure) := by
  obtain ⟨U,T,_,a⟩ := (CircuitTheorems.commitments_and_zk h).finite_verifier
  exact ⟨U,T.reader,a R r⟩

end OwfCommit.MonitoredSessionsChecks
