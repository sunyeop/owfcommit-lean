import OwfCommit.Circuits.Consequences

/-! # Combined public-input, raw-printer and full-log applications -/
namespace OwfCommit.CombinedSecurityChecks

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open CircuitConsequences (security_with_transcripts_and_lengths)
open CanonicalCircuit (OWF Usable usable_iff)
open FlaggedInverter.Printed (ordinary law)
open PrivateDimension (selection selectedWidth)
open ProtocolConstructionEndpoint (protocol)
open WordAlgorithmGrowth (Poly)
open LengthTail (clamp)
open TranscriptBridge (Event)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200

-- Length draws reuse the two endpoints of the admissible interval.
#guard (clamp (⟨1, by decide⟩ : Fin 6) 0).val == 2
#guard (clamp (⟨1, by decide⟩ : Fin 6) 4).val == 4
#guard (clamp (⟨1, by decide⟩ : Fin 6) 7).val == 6
#guard (clamp (⟨5, by decide⟩ : Fin 6) 0).val == 6
#guard (clamp (⟨0, by decide⟩ : Fin 1) 1).val == 1
#guard StringCommitment.indexWidth 0 == 0
#guard StringCommitment.indexWidth 7 == 3
#guard StringCommitment.indexWidth 8 == 4

-- Same rounded width, different circuits. The exact dimension is supplied.
#guard Nat.clog 2 3 == Nat.clog 2 4
#guard selection 0 == [false]
#guard selection 1 == [true]
#guard selection 3 == [false]
#guard selection 4 == [true,true,true]
#guard selectedWidth 4095 == 0
#guard selectedWidth 4096 == 12

example (b : ℕ → Bool) :
    ¬ ∀ d : ℕ, 0 < d → b (Nat.clog 2 d) = decide (2^Nat.clog 2 d = d) :=
  PrivateDimension.no_width_only b

-- The empty description cannot even write a flag for the empty candidate.
example (y : Bits 0) : law (fun _ => 0) (fun _ => []) 0 y = PMF.pure none := by
  apply FlaggedInverter.Printed.invalid
  intro bad
  have h := ((usable_iff _ _ _).mp bad).2.2
  exact (by decide : ¬ 1 ≤ 0) h

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)
local notation "P₀" => protocol h.secure

-- Both directions at fixed output length and fixed function.
example : OWF f ↔ CanonicalCircuit.Evaluated f ∧ FlaggedInverter.Printed.Hard f :=
  CircuitConsequences.owf_iff_flagged_printers f

include h in
example : ∃ M : UniformWordMachine.Machine,
    (∀ n x, StackProgramCompose.Outputs M n (UniformInverter.inputWord n x)
      (List.ofFn (f n x))) ∧
    ∀ A : FairTapeMachine.Code UniformInverter.backend d,
      Negligible (inversionProbability f A.run) :=
  (CircuitConsequences.owf_iff_machine f).mp h

include h in
example (w : ℕ → Message)
    (u : UniformTuringMachine.Polynomial id (fun n => List.replicate n true) w) :
    ∃ B : FairTapeMachine.Code UniformInverter.backend d,
      B.run = ordinary d w ∧
      ∀ g : FunctionFamily d, inversionProbability g B.run = CanonicalCircuit.score w g :=
  FlaggedInverter.Printed.machine h.1.width u

include h in
example (w : ℕ → Message)
    (u : UniformTuringMachine.Polynomial id (fun n => List.replicate n true) w) :
    ∃ B : CircuitAdaptiveInverter.Inverter, B.run d = law d w :=
  (FlaggedInverter.Printed.adaptive h.1.width _).mp ⟨w,u,rfl⟩

example (m : ℕ → ℕ) (p : Poly id m) :
    FrontierCircuit.Strings.Binding P₀ m ∧ PublicLength.Circuit.Binding P₀ m m :=
  ⟨((security_with_transcripts_and_lengths h).lengths.ordinary.all m p).2.1,(security_with_transcripts_and_lengths h).lengths.supplied m p⟩

-- The public value may depend on an arbitrary set of natural numbers.
open scoped Classical in
example (S : Set ℕ) :
    let m := fun n => if n ∈ S then n*n else 0
    PublicLength.Circuit.Binding P₀ m m := by
  intro m
  apply (security_with_transcripts_and_lengths h).lengths.supplied
  refine ⟨1,2,fun n => ?_⟩
  unfold m
  split <;> simp only [id,one_mul,pow_two] <;> nlinarith

example {L G : ℕ → ℕ} (p : Poly id L) (q : Poly id G)
    (A : CircuitStringCommitment.Sender L) (a : FrontierCircuit.Strings.Uniform A) :
    ∃ η : ℕ → ℝ≥0∞, Negligible η ∧ ∀ n s, s ≤ G n → ∀ l (le : l ≤ L n),
      ENNReal.ofReal |PublicLength.Circuit.prefixGap P₀ A n s l le| ≤ η n :=
  (security_with_transcripts_and_lengths h).lengths.uniform L G p q A a

-- One simulator works for every witness, including non-qubit private dimensions.
example :
    ∃ (U : TranscriptBuffer.Processor) (S : TranscriptCircuit.Simulator U),
      (∀ {K R} (D : WitnessPreservingReduction K R), PrivateDimension.Secure D S P₀) ∧
      ∀ R, MachineNP.IsNP R → TranscriptSecurity.Argument h S R := by
  obtain ⟨U,T,t,a⟩ := (security_with_transcripts_and_lengths h).arguments
  exact ⟨U,T,(t PrivateDimension.selector).accuracy,a⟩

section
open PrivateDimension (Plan Pair Accurate)
open TranscriptBridge (logFor sector fullReal)
open CompiledViews (withReference)

variable {K R} {D : WitnessPreservingReduction K R} {A : TranscriptCircuit.Subject}
  {n : ℕ} {X : TrueSample R} {O : Plan X.privateDim}
  {v : Pair ((X.privateDim*O.size)*X.referenceDim)} {ε : ℝ≥0∞}

example (ok : Accurate D A P₀ n X O v ε) (t : List Event) :
    (∑ c with O.read c = t, sector c c (PrivateDimension.joint
      (d := X.privateDim*O.size) (r := X.referenceDim) (v.state false))) =
    ∑ j with (logFor A.system A.verifier P₀ n D X).decode j = t,
      sector j j (fullReal A.system A.verifier P₀ n D X) :=
  ok.event t

example (ok : Accurate D A P₀ n X O v ε) (e : ℕ)
    (G : Channel (X.privateDim*O.size) e) :
    (Channel.mapViews v.views (withReference G X.referenceDim)).traceDistance ≤ ε :=
  ok.post G

end
end OwfCommit.CombinedSecurityChecks
