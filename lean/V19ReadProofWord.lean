import V19ReadProofReverse
import V19RoutineProofTotal
import V19RoutineProofWidth

/-! Total generation of physical commands from an arbitrary clocked quantum
code. The success bit checks both decoding and the readout coordinates. -/
namespace OwfCommit.V19ReadProofWord

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofPredicate (Checks natLt transfer)
open V19CircuitProofPacket (cat)
open V19UniformInverter (QuantumCode Readout inputWord blockWord)
open V19FairTapeMachine (WidthCode)
open V19GateStream (Block rawStep decode)
open V19DecodeProofBlock (candidate result fields valid)
open V19DecodeProofList (Commands)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def ok {a : ℕ → ℕ} (P : QuantumCode a) (n b : ℕ) (x : Bits (a n)) : Bool :=
  (P.parsed n x).any (fun d => decide (P.layout.Fits b d.qubits))

def stream {a : ℕ → ℕ} (P : QuantumCode a) (n : ℕ) (x : Bits (a n)) : Word :=
  V19RoutineProofTotal.output (P.machine.run n (inputWord n x))

theorem parsed {a : ℕ → ℕ} (P : QuantumCode a) (n : ℕ) (x : Bits (a n)) :
    P.parsed n x = decode (stream P n x) := by
  unfold QuantumCode.parsed stream
  cases P.machine.run n (inputWord n x) with
  | none => rfl
  | some z => exact V19GateStream.decodeMetered_fst z.output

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
  rw [parsed,result,ite_eq_left ((V19DecodeProofBlock.accepts _).mpr h.1)]

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem fits (R : Readout) {q : X → ℕ} (input : Fits r u)
    (N : Computes r u (digits n)) (Q : Computes r u (digits q)) :
    Checks r u (fun x => R.Fits (n x) (q x)) := by
  have A := number input R.flag
  have F := plus input (number input R.first) N
  have bounds := V19RoutineProofPredicate.and input (natLt input A Q)
    (V19RoutineProofPredicate.not input (natLt input Q F))
  by_cases h : R.flag < R.first
  · exact transfer bounds (fun x => by simp [Readout.Fits,h])
  · exact transfer (V19RoutineProofPredicate.and input bounds
      (V19RoutineProofPredicate.not input (natLt input A F)))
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
    (V19RoutineProofTotal.machine input P.machine
      (cat input (V19DecodeProofField.unary input N) Xc) N).2.1
  have F := fields input V
  have layout := fits P.layout input (V19RoutineProofWidth.invoke B input N) F.qubits
  refine ⟨fun i => candidate (stream P (n i) (x i)), F.qubits,
    V19ReadProofReverse.commands P.mode input F, ?_, fun i => sound P _ _ (x i)⟩
  exact (V19HonestProofBits.both input (valid input V) layout).output
    (fun i => by rw [check])

end OwfCommit.V19ReadProofWord
