import OwfCommit.CircuitTheorems

/-!
# Printing a single gate list before the input length is observed
-/
namespace OwfCommit.PrecomputedGateListsChecks

open ArgumentReduction
open PrintedCircuit.Static (Advance Verifier Form)
open PrintedCircuit.Static.Window (FixedBit Station)
open PrintedCircuit.Static.Verifier (RoundLaw law)
open CircuitTheorems (Argument PrecomputedVerifierSecurity)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open SharedOpeningProgram (Hardware)
open TranscriptCircuit (SlotsDecoder)
open UniformDirectedCompiler (Compiler)
open TranscriptBuffer (Processor)
open MachineNP (IsNP)
open InputSizedVerifier (native)
open AdaptiveVerifier (size width input)
open PrintedCircuit.Static.Dialogue (Law Stack Fixed)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 390000

example (c k : ℕ) (T : Law (width (c := c) (k := k))) :
    Stack size input T ↔ Fixed size Form.padded.word T := Form.by_size c k T

variable {R : Relation} (A : FixedBit) (B : Station R) (V : Verifier)

example (n : ℕ) (w z : Message) :
    let x := A.later.clip n w
    let y := A.later.clip n z
    (⟨_,A.later.circuit.device (PrintedCircuit.Static.Window.word x).length⟩ :
      (m : ℕ) × Cslib.Quantum.Circuit m) =
      ⟨_,A.later.circuit.device (PrintedCircuit.Static.Window.word y).length⟩ :=
  A.later.same_circuit_at_parameter n w z

example : Advance B.first.circuit id CircuitAdaptiveSource.request ∧ B.later.Before :=
  ⟨B.first.ready,B.later.ready⟩

example (p : V.form = .padded) (x y : V.Domain) (e : size x = size y) :
    (V.form.word x).length = (V.form.word y).length :=
  (Advance.same (V.ready p) x y e).1

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

example (N : Hardware) :
    ∃ W : Verifier, W.form = .padded ∧ W.Before ∧ W.Implements N ∧
      W.Sessions (protocol h.secure) N := (CircuitTheorems.commitments_and_zk h).lists.finite N

example (T : RoundLaw) :
    (∃ N : Hardware, law (protocol h.secure) native N = T) ↔
    ∃ W : Verifier, W.form = .padded ∧ W.Before ∧
      law (protocol h.secure) CircuitContinuation.programs W.port = T :=
  (CircuitTheorems.commitments_and_zk h).lists.laws T

example (r : IsNP R) :
    ∃ (U : Processor) (L : SlotsDecoder U) (D : Compiler R),
      Argument D L (protocol h.secure) ∧ PrecomputedVerifierSecurity D L (protocol h.secure) := by
  obtain ⟨U,T,_,a⟩ := (CircuitTheorems.commitments_and_zk h).precomputed_verifier
  exact ⟨U,T.reader,a R r⟩

end OwfCommit.PrecomputedGateListsChecks
