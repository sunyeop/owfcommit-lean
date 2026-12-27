import OwfCommit.Circuits.Printing.Traffic

/-!
# Equality of the classes of observable round operations

A law here acts on arbitrary joint inputs. It includes a classical
monitor of any finite size, with an arbitrary event update function.
One and the same circuit or program must satisfy every test in a law.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol VerifiedSimulation
open SharedOpeningProgram (Hardware)
open InputSizedVerifier (native)
open TranscriptBridge (Update)
open RoundScheduleTraffic (Guard)
open HonestImplementationTiming (Protocol)
open WordAlgorithmGrowth (Poly)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (code)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

abbrev RoundLaw :=
  ∀ (J : Round), Cycle J.h → ∀ (m : ℕ), Update m → ∀ r : ℕ,
    JointOperator (J.d*m) r → JointOperator (J.d*m) r

def law (P : BitProtocol) (F : NativePrograms) (A : F.Verifier) : RoundLaw :=
  fun J C m δ _ ρ =>
    (SampledHonest.realRound (TranscriptBridge.programs F)
      (TranscriptBridge.observed F A J.d δ) P J.n J.h J.graph C (J.d*m) J.i).branch () ρ

local notation "A" => CircuitContinuation.programs

theorem law_eq_iff (P : BitProtocol) (V : Verifier) (N : Hardware) :
    law P A V.port = law P native N ↔ V.Sessions P N := by
  constructor
  · intro h J C m δ r ρ
    exact congrArg (fun f : RoundLaw => f J C m δ r ρ) h
  · intro h
    funext J C m δ r ρ
    exact h J C δ ρ

theorem class_iff {P : BitProtocol} (E : Protocol P)
    {U : ℕ → ℕ} (p : Poly id U) (g : ∀ n, Guard P n (U n)) (T : RoundLaw) :
    (∃ N : Hardware, law P native N = T) ↔
      ∃ V : Verifier, law P A V.port = T := by
  constructor
  · rintro ⟨N,rfl⟩
    obtain ⟨V,_,_,h⟩ := traffic N E p g
    exact ⟨V,(law_eq_iff P V N).mpr h⟩
  · rintro ⟨V,rfl⟩
    obtain ⟨N,_,h⟩ := V.unguarded
    exact ⟨N,((law_eq_iff P V N).mpr (h P)).symm⟩

theorem session_iff {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (T : RoundLaw) :
    (∃ N : Hardware, law (protocol hf) native N = T) ↔
      ∃ V : Verifier, law (protocol hf) A V.port = T := by
  obtain ⟨U,p,g⟩ := RoundScheduleTraffic.guard
    (normalized hf).secure (code hf) (normalized hf).code
  exact class_iff
    (HonestImplementationEndpoint.machine (normalized hf).secure (code hf) (normalized hf).code) p g T

end
end OwfCommit.PrintedCircuit.Static.Verifier
