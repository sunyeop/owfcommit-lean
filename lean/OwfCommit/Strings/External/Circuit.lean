import OwfCommit.Strings.External.Universal
import OwfCommit.Circuits.Frontier.StringGame
import OwfCommit.Circuits.Frontier.Device
import OwfCommit.Circuits.Honest.PublicLength

/-!
# The public-length theorem with TM0-generated Frontier circuits

For each uniform string sender and polynomial upper bound the one-bit
circuit is fixed independently of the actual sequence. A polynomial
time generator for that sequence is unnecessary in the security claim.
-/
namespace OwfCommit.LengthCircuit

open WordAlgorithmGrowth (Poly)
open FrontierCircuit (Device)
open CircuitModel (Network)
open CircuitStringCommitment (Sender Budget)
open FrontierCircuit.Strings (Uniform Generated Binding gap)
open LengthBridge (SimultaneousBinding)
open CircuitPublicLength (Supplied Scheduled)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open StringCommitment (Public indexWidth)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800

variable {P : BitProtocol} {m : ℕ → ℕ}

/-- Given any polynomial bound on the session count, construct a generated
upper bound and a bit circuit whose nonnegative gap controls the squared
string gap. The circuit samples both a position and a candidate length. -/
theorem exists_bit_device_for_scheduled_length (ok : Public P) (poly : Poly id m) (A : Sender m) (a : Uniform A) :
    ∃ (U : ℕ → ℕ) (B : Device), Generated U ∧ (∀ n, m n ≤ U n) ∧
      ∀ n, 0 ≤ (Device.execution.openingTest P B n).signedGap P n ∧
        (gap P A n)^2 ≤ 2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^2 *
          (Device.execution.openingTest P B n).signedGap P n := by
  obtain ⟨U,M,cap⟩ := LengthPool.exists_generated_upper_bound poly
  have old := ((FrontierCircuit.Strings.uniform_iff A).mp a).uniform
  obtain ⟨R,T,e,_,h⟩ := LengthPool.exists_bit_sender_for_all_lengths ok M A.compile old.compile
  let N := Network.ofHardware T
  refine ⟨U,Device.ofNetwork N,FrontierCircuit.Strings.generated_iff.mpr M,cap,fun n => ?_⟩
  have same : Device.execution.openingTest P (Device.ofNetwork N) n =
      FixedExecution.execution.openingTest P T n :=
    ((Device.ofNetwork N).opening_eq (Device.realize N) P n).trans
      (Network.raise P T n (fun _ => true))
  rw [same,(FrontierCircuit.Strings.machine P A n a).2,
    LengthBridge.resize_gap P (g := fun _ => m n) e (n := n) rfl]
  exact ⟨(h n).1,(h n).2 (m n) (cap n)⟩

theorem binding (ok : Public P) (single : CollapseBinding Device.execution P)
    (poly : Poly id m) : Binding P m := by
  intro A a
  obtain ⟨U,B,M,_,h⟩ := exists_bit_device_for_scheduled_length ok poly A a
  exact LengthAverage.negligible
    (StringCommitment.length_poly (FrontierCircuit.Strings.generated_iff.mp M))
    (gap P A) (fun n => (Device.execution.openingTest P B n).signedGap P n)
    (fun n => (h n).2) (single B)

/-- For every polynomially bounded external schedule, the same protocol
has the honest resource bounds, the three security properties and a
polynomial circuit size bound for each uniform sender. A fixed sender
also admits a binding bound uniform over shorter lengths. -/
structure Complete (P : BitProtocol) : Prop where
  supplied : Supplied P
  all : ∀ m : ℕ → ℕ, Poly id m →
    Scheduled P m ∧ Binding P m ∧ ∀ A : Sender m, Uniform A → Budget P A
  simultaneous : ∀ U, Poly id U → SimultaneousBinding P U

/-- The bit protocol constructed from the one-way function meets these
guarantees without an algorithm for the external schedule. -/
theorem security_for_external_lengths {d : ℕ → ℕ} {f : FunctionFamily d} (h : Secure f) :
    Complete (protocol h) := by
  have ok := StringCommitment.public_protocol h
  have one := FixedExecution.collapse_binding h
  refine ⟨CircuitPublicLength.supplied h,?_,fun _ p =>
    LengthPool.simultaneous ok one p⟩
  intro g poly
  have b := LengthPool.binding ok one poly
  exact ⟨CircuitPublicLength.scheduled h poly b,
    (FrontierCircuit.Strings.binding_iff _ _).mpr b,
    fun A => FrontierCircuit.Strings.budget A h poly⟩

end
end OwfCommit.LengthCircuit
