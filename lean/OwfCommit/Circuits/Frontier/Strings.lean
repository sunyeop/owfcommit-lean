import OwfCommit.Circuits.Frontier.StringGame
import OwfCommit.Strings.External.BridgeEnvelopeScalar
import OwfCommit.Circuits.Frontier.Basic

/-!
# Unary, binary and externally selected string lengths

The generators in these statements use Mathlib TM0. A binary value needs
an additional size bound. The finite-menu result does not require a
program selecting the member of the menu at each security parameter.
-/
namespace OwfCommit.FrontierCircuit.Strings

open Filter
open PermutationIndexDivide (value)
open StackProgramUnary (ones)
open UniformTuringMachine (Polynomial)
open UniformWordMachine (Machine)
open WordAlgorithmGrowth (Poly)
open LengthBridge (Response resize advantageAt lengthMean)
open CircuitStringCommitment (Sender Budget)
open ProtocolConstructionEndpoint (protocol)
open CircuitPublicLength (Scheduled Supplied)
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {m L : ℕ → ℕ} {P : BitProtocol}

def Output (decode : Message → ℕ) (m : ℕ → ℕ) : Prop :=
  ∃ w, Polynomial id ones w ∧ ∀ n, decode (w n) = m n

theorem output_iff (decode : Message → ℕ) :
    Output decode m ↔ ∃ M : Machine, ∀ n, ∃ r,
      M.run n (ones n) = some r ∧ decode r.output = m n := by
  have fit : Poly id (fun n => (ones n).length) := by
    simp only [ones,List.length_replicate]
    exact WordAlgorithmGrowth.self id
  constructor
  · rintro ⟨w,g,h⟩
    obtain ⟨M,ok⟩ := (UniformTuringMachine.machine_iff fit).mp g
    refine ⟨M,fun n => ?_⟩
    obtain ⟨r,a,b⟩ := ok n
    exact ⟨r,a,by rw [b,h]⟩
  · rintro ⟨M,h⟩
    choose r ok out using h
    exact ⟨fun n => (r n).output,(UniformTuringMachine.machine_iff fit).mpr
      ⟨M,fun n => ⟨r n,ok n,rfl⟩⟩,out⟩

theorem length_iff : Generated m ↔ Output List.length m := by
  rw [generated_iff,LengthBridge.generated_iff_length,output_iff]

theorem binary_iff : Generated m ↔ Poly id m ∧ Output value m := by
  rw [generated_iff,LengthBridge.generated_iff_binary,output_iff]
  rfl

theorem binary_exponential : Output value (fun n => 2^n) ∧ ¬Generated (fun n => 2^n) :=
  ⟨(output_iff value).mpr LengthBridge.binary_exponential.1,
    fun h => LengthBridge.binary_exponential.2 (generated_iff.mp h)⟩

theorem mean_square_iff (poly : Poly id L) :
    (∀ m : ℕ → ℕ, (∀ n, m n ≤ L n) → Binding P m) ↔
      ∀ {base : ℕ → ℕ} (A : StringCommitment.Sender base) (R : Response A),
        StringCommitment.Uniform (resize A R L) →
        Negligible (lengthMean L (fun n l => (advantageAt P A R n l)^2)) := by
  simp only [binding_iff]
  exact LengthBridge.binding_iff_mean_square poly

variable {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f)

structure Results (P : BitProtocol) : Prop where
  publicLengths : Supplied P
  generated : ∀ m, Generated m → GateProgramSecurity.Strings P m ∧ Binding P m
  time : ∀ m, Poly id m → ∀ A : Sender m, Uniform A → Budget P A
  menu : ∀ {α : Type} [Finite α] (family : α → ℕ → ℕ),
    (∀ i, Generated (family i)) → ∀ m, (∀ᶠ n in atTop, ∃ i, m n = family i n) →
      Scheduled P m ∧ Binding P m
  separated : ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 2*n+1 ≤ m n ∧ m n ≤ 2*n+2) ∧
    ¬Generated m ∧ ¬StringCommitment.Efficient P m ∧ Scheduled P m ∧ Binding P m

theorem results : Results (protocol h.secure) := by
  have old := security_from_frontier_circuits h
  refine ⟨old.supplied,?_,fun _ p A a => budget A h.secure p a,?_,?_⟩
  · intro m g
    have S := old.strings m (nand_generated_iff.mp g)
    exact ⟨S,(binding_iff _ _).mpr S.2.2.2.1⟩
  · intro α inst family g m cover
    have S := old.supplied.finite family (fun i => nand_generated_iff.mp (g i)) m cover
    exact ⟨S,(binding_iff _ _).mpr S.binding⟩
  · obtain ⟨m,inc,len,miss,slow,S⟩ := CircuitPublicLength.separation h.secure
    exact ⟨m,inc,len,fun g => miss (nand_generated_iff.mp g),slow,S,(binding_iff _ _).mpr S.binding⟩

end
end OwfCommit.FrontierCircuit.Strings
