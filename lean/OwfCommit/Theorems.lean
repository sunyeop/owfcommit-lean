import OwfCommit.Protocol.NPArguments
import OwfCommit.Arguments.Reduction.MachineNPEquivalence
import OwfCommit.Strings.Security
import OwfCommit.Strings.Costs
import OwfCommit.Simulation.RetainedOutput

/-!
# Commitments and statistical zero knowledge from a post-quantum one-way function

The main theorem starts from a deterministic evaluator and negligible inversion
probability on uniform inputs. The machine model and the gate set are fixed before the
function family is chosen.

The construction uses the same bit protocol for all uniformly generated string lengths
and all NP relations. The NP hypothesis gives a polynomial witness bound and a finite
machine deciding the relation. The proof constructs the graph reduction, argument and
simulator.
-/
namespace OwfCommit.Theorems

open ArgumentReduction
open FixedExecution (execution)
open ProtocolConstructionEndpoint (protocol)
open NPArguments (Argument)
open MachineNP (IsNP)

variable {d : ℕ → ℕ} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)

/-- For every output width function, each one-way family in the fixed model yields a secure
bit commitment. -/
theorem bit_commitment (length : ℕ → ℕ) :
    MainClaim (FairTapeMachine.original UniformInverter.backend length) execution :=
  FixedExecution.commitment_of_one_wayness length

/-- Use the machine deciding the NP relation to construct the witness-preserving reduction
to directed Hamiltonian cycle and the resulting argument. -/
theorem np_argument (R : Relation) (hR : IsNP R) : Argument hf R :=
  NPArguments.argument_of_verifier hf R (MachineNP.circuits_of_machine hR)

/-- Choose the bit protocol before the NP relation. The protocol has perfect correctness,
statistical hiding, collapse-binding and uniform classical polynomial-time honest
parties. -/
theorem bit_commitment_and_np_argument :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) ∧
      ∀ R, IsNP R → Argument hf R := by
  obtain ⟨fast,correct,hide,bind⟩ := FixedExecution.commitment hf
  exact ⟨fast,correct,hide,bind,np_argument hf⟩

/-- Run the bit protocol sequentially with fresh honest tapes for each position. An
efficient generator determines the public length. The binding experiment verifies the
full opening before testing the measurement of the message. -/
theorem string_commitment {m : ℕ → ℕ} (M : StringCommitment.Generated m) :
    StringCommitment.Efficient (protocol hf) m ∧ StringCommitment.Correct (protocol hf) m ∧
    StringHiding.Hiding (protocol hf) m ∧ StringCommitment.Binding (protocol hf) m :=
  ⟨StringCommitment.efficient (FixedExecution.commitment hf).1 M, StringCommitment.security_of_generated_length hf M⟩

/-- A polynomial with natural coefficients gives an efficient generator for the public
message length. -/
theorem polynomial_length_commitment (p : Polynomial ℕ) :
    let m := fun n => p.eval n
    StringCommitment.Efficient (protocol hf) m ∧ StringCommitment.Correct (protocol hf) m ∧
    StringHiding.Hiding (protocol hf) m ∧ StringCommitment.Binding (protocol hf) m :=
  string_commitment hf (StringCommitment.polynomial_length p)

/-- A local readout of the verifier's retained state preserves the simulation guarantee
jointly with the reference. The readout can include messages saved in classical
registers. -/
theorem np_argument_with_readouts (R : Relation) (hR : IsNP R) : RetainedView.Argument hf R :=
  RetainedView.extend hf (np_argument hf R hR)

open UniformInverter (backend inputWord ClassicalCode)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)

/-- An evaluator that halts with the prescribed output on every input also bounds the output
length by its running time, including at `n = 0`. -/
theorem owf_of_total_evaluator (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    IsPostQuantumOWF (FairTapeMachine.original backend d) f := by
  have bound : ∀ n, d n ≤ M.fuel n := by
    intro n
    obtain ⟨a,run,out⟩ := computes n (fun _ => false)
    have h := M.run_bounds run
    have size : a.output.length = d n := by rw [out,List.length_ofFn]
    exact size ▸ h.1.trans h.2
  have poly : PooledInverterSynthesis.Polynomial d := ⟨M.coefficient,M.degree,bound⟩
  let C : ClassicalCode d := ⟨M,poly⟩
  refine ⟨poly,⟨C,?_⟩,secure⟩
  change C.eval = f
  funext n x
  obtain ⟨a,run,out⟩ := computes n x
  have len : a.output.length = d n := by rw [out,List.length_ofFn]
  exact List.ofFn_injective ((C.eval_valid n x run len).trans out)

/-- A one-way family exists if and only if there is one with a total evaluator that writes
the prescribed output. The forward direction may change the output width during
normalization. -/
theorem exists_owf_iff_total_evaluator :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF
      (FairTapeMachine.original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w) (M : Machine),
      (∀ n x, Outputs M n (inputWord n x) (List.ofFn (g n x))) ∧
      ∀ A : FairTapeMachine.Code backend w, Negligible (inversionProbability g A.run) := by
  constructor
  · rintro ⟨w,g,h⟩
    let N := LengthNormalization.normalized h
    exact ⟨N.width,N.g,N.evaluator.machine,N.total,N.secure.oneWay⟩
  · rintro ⟨w,g,M,compute,secure⟩
    exact ⟨w,g,owf_of_total_evaluator M compute secure⟩

/-- Assume a polynomially clocked evaluator writes the prescribed output on every input and
every uniform inverter in the fixed model has negligible success. One bit protocol then
gives secure commitments to bits and strings of any uniformly generated public length,
together with statistical zero-knowledge arguments for all NP relations. -/
theorem commitments_and_zk (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    let h := owf_of_total_evaluator M computes secure
    let P := protocol h
    execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧
      StatisticallyHiding execution P ∧ CollapseBinding execution P ∧
      (∀ m, StringCommitment.Generated m →
        StringCommitment.Efficient P m ∧ StringCommitment.Correct P m ∧
        StringHiding.Hiding P m ∧ StringCommitment.Binding P m) ∧
      ∀ R, IsNP R → RetainedView.Argument h R := by
  intro h P
  obtain ⟨fast,correct,hide,bind⟩ := FixedExecution.commitment h
  exact ⟨fast,correct,hide,bind,fun _ M => string_commitment h M,np_argument_with_readouts h⟩

end OwfCommit.Theorems
