import V19Theorems

/-! Check the public conclusions by applying each theorem at its advertised
type. Each example lists its own hypotheses so that an added premise or a
weaker conclusion fails elaboration. -/
namespace OwfCommit.ClaimChecks

open ArgumentReduction (Relation)
open V19FixedExecution (execution)
open V19ConstructProofEndpoint (protocol)
open V19UniformInverter (backend inputWord)
open V19UniformWordMachine (Machine)
open V19StackProofCompose (Outputs)

example (d : ℕ → ℕ) :
    MainClaim (V19FairTapeMachine.original backend d) execution :=
  V19Theorems.commitment d

example (R : Relation) :
    V19MachineNP.IsNP R ↔ V19NP.IsNP R :=
  V19MachineNP.equivalent R

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original backend d) f)
    (R : Relation) (hR : V19MachineNP.IsNP R) :
    V19Main.Argument hf R :=
  V19Theorems.argument hf R hR

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original backend d) f) :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) ∧
      ∀ R : Relation, V19MachineNP.IsNP R → V19Main.Argument hf R :=
  V19Theorems.both hf

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original backend d) f)
    {m : ℕ → ℕ} (M : V19String.Generated m) :
    V19String.Efficient (protocol hf) m ∧ V19String.Correct (protocol hf) m ∧
      V19StringHiding.Hiding (protocol hf) m ∧ V19String.Binding (protocol hf) m :=
  V19Theorems.strings hf M

-- One uniform implementation realizes the exact signed gap at every n.
-- Spell out the padding so changes to the index width are also checked.
example {P : BitProtocol} {m : ℕ → ℕ}
    (ok : V19String.Public P) (M : V19String.Generated m)
    (A : V19String.Sender m) (a : V19String.Uniform A) :
    ∃ B : V19SharedOpeningProgram.Hardware, ∀ n,
      (execution.openingTest P B n).signedGap P n =
        ((2 ^ Nat.clog 2 (m n + 1) : ℕ) : ℝ)⁻¹ * V19String.gap P A n :=
  V19String.reduction ok M A a

example {d : ℕ → ℕ} {f : FunctionFamily d} (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : V19FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    IsPostQuantumOWF (V19FairTapeMachine.original backend d) f :=
  V19Theorems.of_evaluator M computes secure

example :
    (∃ (d : ℕ → ℕ) (f : FunctionFamily d),
      IsPostQuantumOWF (V19FairTapeMachine.original backend d) f) ↔
    ∃ (d : ℕ → ℕ) (f : FunctionFamily d) (M : Machine),
      (∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x))) ∧
      ∀ A : V19FairTapeMachine.Code backend d, Negligible (inversionProbability f A.run) :=
  V19Theorems.existence_iff

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original backend d) f)
    (R : Relation) (hR : V19MachineNP.IsNP R) :
    V19Retained.Argument hf R :=
  V19Theorems.readouts hf R hR

-- Start from a returning evaluator. There is one protocol for the bit
-- conclusion, every supported length and the arguments for all relations.
example {d : ℕ → ℕ} {f : FunctionFamily d} (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : V19FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    let h := V19Theorems.of_evaluator M computes secure
    let P := protocol h
    V19HonestProofTiming.Efficient P ∧ PerfectlyCorrect P ∧
      StatisticallyHiding execution P ∧ CollapseBinding execution P ∧
      (∀ m, V19String.Generated m →
        V19String.Efficient P m ∧ V19String.Correct P m ∧
        V19StringHiding.Hiding P m ∧ V19String.Binding P m) ∧
      ∀ R : Relation, V19MachineNP.IsNP R → V19Retained.Argument h R :=
  V19Theorems.main M computes secure

example {m : ℕ → ℕ} (P : BitProtocol) (A : V19String.Sender m) (n : ℕ)
    (empty : m n = 0) : V19String.gap P A n = 0 :=
  V19String.empty_gap P A n empty

example (l : ℕ) :
    l + 1 ≤ 2 ^ Nat.clog 2 (l+1) ∧ 2 ^ Nat.clog 2 (l+1) ≤ 2 * (l + 1) :=
  V19String.padding_bounds l

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original backend d) f)
    (p : Polynomial ℕ) :
    let m : ℕ → ℕ := fun n => p.eval n
    V19String.Efficient (protocol hf) m ∧ V19String.Correct (protocol hf) m ∧
      V19StringHiding.Hiding (protocol hf) m ∧ V19String.Binding (protocol hf) m :=
  V19Theorems.polynomial_strings hf p

end OwfCommit.ClaimChecks
