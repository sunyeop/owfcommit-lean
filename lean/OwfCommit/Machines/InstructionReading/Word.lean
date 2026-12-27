import OwfCommit.Machines.InstructionReading.Reverse
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.Machines.WordAlgorithms.Width

/-! Total generation of physical commands from an arbitrary clocked quantum
code. The success bit checks both decoding and the readout coordinates. -/
namespace OwfCommit.InstructionReaderWord

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmPredicate (Checks natLt transfer)
open GateArithmeticPacket (cat)
open UniformInverter (QuantumCode Readout inputWord blockWord)
open FairTapeMachine (WidthCode)
open GateStream (Block rawStep decode)
open VerifierInputBlock (candidate result fields valid)
open VerifierInputList (Commands)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def ok {a : ℕ → ℕ} (P : QuantumCode a) (n b : ℕ) (x : Bits (a n)) : Bool :=
  (P.parsed n x).any (fun d => decide (P.layout.Fits b d.qubits))

def stream {a : ℕ → ℕ} (P : QuantumCode a) (n : ℕ) (x : Bits (a n)) : Word :=
  WordAlgorithmTotal.output (P.machine.run n (inputWord n x))

theorem parsed {a : ℕ → ℕ} (P : QuantumCode a) (n : ℕ) (x : Bits (a n)) :
    P.parsed n x = decode (stream P n x) := by
  unfold QuantumCode.parsed stream
  cases P.machine.run n (inputWord n x) with
  | none => rfl
  | some z => exact GateStream.decodeMetered_fst z.output

theorem check {a : ℕ → ℕ} (P : QuantumCode a) (n b : ℕ) (x : Bits (a n)) :
    ok P n b x = ((decode (stream P n x)).isSome &&
      decide (P.layout.Fits b (candidate (stream P n x)).qubits)) := by
  rw [ok,parsed,result]
  split <;> rfl

theorem sound {a : ℕ → ℕ} (P : QuantumCode a) (n b : ℕ) (x : Bits (a n))
    (h : ok P n b x = true) :
    P.parsed n x = some (candidate (stream P n x)) ∧
    P.layout.Fits b (candidate (stream P n x)).qubits := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨?_,h.2⟩
  rw [parsed,result,ite_eq_left ((VerifierInputBlock.accepts _).mpr h.1)]

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem fits (R : Readout) {q : X → ℕ} (input : Fits r u)
    (N : Computes r u (digits n)) (Q : Computes r u (digits q)) :
    Checks r u (fun x => R.Fits (n x) (q x)) := by
  have A := number input R.flag
  have F := plus input (number input R.first) N
  have bounds := WordAlgorithmPredicate.and input (natLt input A Q)
    (WordAlgorithmPredicate.not input (natLt input Q F))
  by_cases h : R.flag < R.first
  · exact transfer bounds (fun x => by simp [Readout.Fits,h])
  · exact transfer (WordAlgorithmPredicate.and input bounds
      (WordAlgorithmPredicate.not input (natLt input A F)))
      (fun x => by simp [Readout.Fits,h,and_assoc])

theorem generate {a b : ℕ → ℕ} (P : QuantumCode a) (B : WidthCode b)
    (x : ∀ i : X, Bits (a (n i))) (input : Fits r u) (N : Computes r u (digits n))
    (Xc : Computes r u (fun i => List.ofFn (x i))) :
    ∃ D : X → Block, Computes r u (digits fun i => (D i).qubits) ∧
      Commands r u (fun i => (blockWord P.mode (D i)).map rawStep) ∧
      Computes r u (fun i => [ok P (n i) (b (n i)) (x i)]) ∧
      ∀ i, ok P (n i) (b (n i)) (x i) = true →
        P.parsed (n i) (x i) = some (D i) ∧ P.layout.Fits (b (n i)) (D i).qubits := by
  have V : Computes r u (fun i => stream P (n i) (x i)) :=
    (WordAlgorithmTotal.machine input P.machine
      (cat input (VerifierInputField.unary input N) Xc) N).2.1
  have F := fields input V
  have layout := fits P.layout input (WordAlgorithmWidth.invoke B input N) F.qubits
  refine ⟨fun i => candidate (stream P (n i) (x i)), F.qubits,
    InstructionReaderReverse.commands P.mode input F, ?_, fun i => sound P _ _ (x i)⟩
  exact (HonestImplementationBits.both input (valid input V) layout).output
    (fun i => by rw [check])

end OwfCommit.InstructionReaderWord
