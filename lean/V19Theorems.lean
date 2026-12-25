import V19Main
import V19MachineNPEquivalence
import V19StringSecurity
import V19StringCosts
import V19RetainedOutput

/-!
# Commitments and statistical zero knowledge from a post-quantum one-way function

The computational models are fixed independently of the function. The
NP hypothesis specifies a polynomial witness bound and one finite,
polynomially clocked machine deciding the relation. The graph reduction,
protocol and simulator are provided by the conclusion.
-/
namespace OwfCommit.V19Theorems

open ArgumentReduction
open V19FixedExecution (execution)
open V19ConstructProofEndpoint (protocol)
open V19Main (Argument)
open V19MachineNP (IsNP)

variable {d : ℕ → ℕ} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)

/-- The original commitment goal, using one fixed sender semantics. -/
theorem commitment (length : ℕ → ℕ) :
    MainClaim (V19FairTapeMachine.original V19UniformInverter.backend length) execution :=
  V19FixedExecution.mainClaim length

/-- The verifier is supplied by NP membership. The witness-preserving
reduction to directed Hamiltonian cycle is derived. -/
theorem argument (R : Relation) (hR : IsNP R) : Argument hf R :=
  V19Main.argument hf R (V19MachineNP.of_machine hR)

/-- The same efficient public commitment supports all of the arguments. -/
theorem both :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) ∧
      ∀ R, IsNP R → Argument hf R := by
  obtain ⟨fast,correct,hide,bind⟩ := V19FixedExecution.commitment hf
  exact ⟨fast,correct,hide,bind,argument hf⟩

/-- Commit to all positions sequentially, using independent honest tapes.
The same bit protocol works for every uniformly generated public length. -/
theorem strings {m : ℕ → ℕ} (M : V19String.Generated m) :
    V19String.Efficient (protocol hf) m ∧ V19String.Correct (protocol hf) m ∧
    V19StringHiding.Hiding (protocol hf) m ∧ V19String.Binding (protocol hf) m :=
  ⟨V19String.efficient (V19FixedExecution.commitment hf).1 M, V19String.strings hf M⟩

/-- For a public length specified by an ordinary natural-coefficient
polynomial, the generation condition follows from its expression. -/
theorem polynomial_strings (p : Polynomial ℕ) :
    let m := fun n => p.eval n
    V19String.Efficient (protocol hf) m ∧ V19String.Correct (protocol hf) m ∧
    V19StringHiding.Hiding (protocol hf) m ∧ V19String.Binding (protocol hf) m :=
  strings hf (V19String.polynomial_length p)

/-- The NP simulator also covers any local readout of the retained state,
including a classical register of saved messages, jointly with the reference. -/
theorem readouts (R : Relation) (hR : IsNP R) : V19Retained.Argument hf R :=
  V19Retained.extend hf (argument hf R hR)

open V19UniformInverter (backend inputWord ClassicalCode)
open V19UniformWordMachine (Machine)
open V19StackProofCompose (Outputs)

/-- An evaluator that actually returns exactly the required bits suffices.
The clock already bounds the output length, even when n = 0. -/
theorem of_evaluator (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : V19FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    IsPostQuantumOWF (V19FairTapeMachine.original backend d) f := by
  have bound : ∀ n, d n ≤ M.fuel n := by
    intro n
    obtain ⟨a,run,out⟩ := computes n (fun _ => false)
    have h := M.run_bounds run
    have size : a.output.length = d n := by rw [out,List.length_ofFn]
    exact size ▸ h.1.trans h.2
  have poly : V19PooledInverterSynthesis.Polynomial d := ⟨M.coefficient,M.degree,bound⟩
  let C : ClassicalCode d := ⟨M,poly⟩
  refine ⟨poly,⟨C,?_⟩,secure⟩
  change C.eval = f
  funext n x
  obtain ⟨a,run,out⟩ := computes n x
  have len : a.output.length = d n := by rw [out,List.length_ofFn]
  exact List.ofFn_injective ((C.eval_valid n x run len).trans out)

/-- The existence hypothesis is unchanged if the machine is required to
halt with the exact result. Normalization may change the output width. -/
theorem existence_iff :
    (∃ (w : ℕ → ℕ) (g : FunctionFamily w), IsPostQuantumOWF
      (V19FairTapeMachine.original backend w) g) ↔
    ∃ (w : ℕ → ℕ) (g : FunctionFamily w) (M : Machine),
      (∀ n x, Outputs M n (inputWord n x) (List.ofFn (g n x))) ∧
      ∀ A : V19FairTapeMachine.Code backend w, Negligible (inversionProbability g A.run) := by
  constructor
  · rintro ⟨w,g,h⟩
    let N := V19PadProofNormalize.normalized h
    exact ⟨N.width,N.g,N.evaluator.machine,N.total,N.secure.oneWay⟩
  · rintro ⟨w,g,M,compute,secure⟩
    exact ⟨w,g,of_evaluator M compute secure⟩

/-- Start with the output and security conditions on a single clocked
machine. All bit commitments, string commitments and NP arguments use
the same constructed protocol, with no additional compilation hypotheses. -/
theorem main (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : V19FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    let h := of_evaluator M computes secure
    let P := protocol h
    execution.uniformClassicalP P ∧ PerfectlyCorrect P ∧
      StatisticallyHiding execution P ∧ CollapseBinding execution P ∧
      (∀ m, V19String.Generated m →
        V19String.Efficient P m ∧ V19String.Correct P m ∧
        V19StringHiding.Hiding P m ∧ V19String.Binding P m) ∧
      ∀ R, IsNP R → V19Retained.Argument h R := by
  intro h P
  obtain ⟨fast,correct,hide,bind⟩ := V19FixedExecution.commitment h
  exact ⟨fast,correct,hide,bind,fun _ M => strings h M,readouts h⟩

end OwfCommit.V19Theorems
