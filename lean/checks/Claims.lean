import OwfCommit.Theorems

/-! Check the public conclusions by applying each theorem at its advertised
type. Each example lists its own hypotheses so that an added premise or a
weaker conclusion fails elaboration. -/
namespace OwfCommit.ClaimChecks

open ArgumentReduction (Relation)
open FixedExecution (execution)
open ProtocolConstructionEndpoint (protocol)
open UniformInverter (backend inputWord)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)

example (d : ℕ → ℕ) :
    MainClaim (FairTapeMachine.original backend d) execution :=
  Theorems.bit_commitment d

example (R : Relation) :
    MachineNP.IsNP R ↔ CircuitNP.IsNP R :=
  MachineNP.isNP_iff_uniform_circuits R

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original backend d) f)
    (R : Relation) (hR : MachineNP.IsNP R) :
    NPArguments.Argument hf R :=
  Theorems.np_argument hf R hR

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original backend d) f) :
    execution.uniformClassicalP (protocol hf) ∧ PerfectlyCorrect (protocol hf) ∧
      StatisticallyHiding execution (protocol hf) ∧ CollapseBinding execution (protocol hf) ∧
      ∀ R : Relation, MachineNP.IsNP R → NPArguments.Argument hf R :=
  Theorems.bit_commitment_and_np_argument hf

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original backend d) f)
    {m : ℕ → ℕ} (M : StringCommitment.Generated m) :
    StringCommitment.Efficient (protocol hf) m ∧ StringCommitment.Correct (protocol hf) m ∧
      StringHiding.Hiding (protocol hf) m ∧ StringCommitment.Binding (protocol hf) m :=
  Theorems.string_commitment hf M

-- One uniform implementation realizes the exact signed gap at every n.
-- Spell out the padding so changes to the index width are also checked.
example {P : BitProtocol} {m : ℕ → ℕ}
    (ok : StringCommitment.Public P) (M : StringCommitment.Generated m)
    (A : StringCommitment.Sender m) (a : StringCommitment.Uniform A) :
    ∃ B : SharedOpeningProgram.Hardware, ∀ n,
      (execution.openingTest P B n).signedGap P n =
        ((2 ^ Nat.clog 2 (m n + 1) : ℕ) : ℝ)⁻¹ * StringCommitment.gap P A n :=
  StringCommitment.exists_bit_sender_with_scaled_gap ok M A a

example {d : ℕ → ℕ} {f : FunctionFamily d} (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    IsPostQuantumOWF (FairTapeMachine.original backend d) f :=
  Theorems.owf_of_total_evaluator M computes secure

example :
    (∃ (d : ℕ → ℕ) (f : FunctionFamily d),
      IsPostQuantumOWF (FairTapeMachine.original backend d) f) ↔
    ∃ (d : ℕ → ℕ) (f : FunctionFamily d) (M : Machine),
      (∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x))) ∧
      ∀ A : FairTapeMachine.Code backend d, Negligible (inversionProbability f A.run) :=
  Theorems.exists_owf_iff_total_evaluator

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original backend d) f)
    (R : Relation) (hR : MachineNP.IsNP R) :
    RetainedView.Argument hf R :=
  Theorems.np_argument_with_readouts hf R hR

-- Start from a returning evaluator. There is one protocol for the bit
-- conclusion, every supported length and the arguments for all relations.
example {d : ℕ → ℕ} {f : FunctionFamily d} (M : Machine)
    (computes : ∀ n x, Outputs M n (inputWord n x) (List.ofFn (f n x)))
    (secure : ∀ A : FairTapeMachine.Code backend d,
      Negligible (inversionProbability f A.run)) :
    let h := Theorems.owf_of_total_evaluator M computes secure
    let P := protocol h
    HonestImplementationTiming.Efficient P ∧ PerfectlyCorrect P ∧
      StatisticallyHiding execution P ∧ CollapseBinding execution P ∧
      (∀ m, StringCommitment.Generated m →
        StringCommitment.Efficient P m ∧ StringCommitment.Correct P m ∧
        StringHiding.Hiding P m ∧ StringCommitment.Binding P m) ∧
      ∀ R : Relation, MachineNP.IsNP R → RetainedView.Argument h R :=
  Theorems.commitments_and_zk M computes secure

example {m : ℕ → ℕ} (P : BitProtocol) (A : StringCommitment.Sender m) (n : ℕ)
    (empty : m n = 0) : StringCommitment.gap P A n = 0 :=
  StringCommitment.empty_gap P A n empty

example (l : ℕ) :
    l + 1 ≤ 2 ^ Nat.clog 2 (l+1) ∧ 2 ^ Nat.clog 2 (l+1) ≤ 2 * (l + 1) :=
  StringCommitment.padding_bounds l

example {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original backend d) f)
    (p : Polynomial ℕ) :
    let m : ℕ → ℕ := fun n => p.eval n
    StringCommitment.Efficient (protocol hf) m ∧ StringCommitment.Correct (protocol hf) m ∧
      StringHiding.Hiding (protocol hf) m ∧ StringCommitment.Binding (protocol hf) m :=
  Theorems.polynomial_length_commitment hf p

end OwfCommit.ClaimChecks
