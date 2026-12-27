import OwfCommit.Strings.Compile
import OwfCommit.Strings.Total
import OwfCommit.Strings.Decay
import OwfCommit.Strings.Hiding
import OwfCommit.Strings.Public
import OwfCommit.Model.FixedExecution

/-!
# Sequential commitments to polynomial-length strings

The sender can retain a quantum state and classical control across
sessions. One verifier tape is sampled per position. The verification
projector acts before dephasing the committed string. The witnesses are
never individually measured.
-/
namespace OwfCommit.StringCommitment

open FixedExecution (execution)
open ProtocolConstructionEndpoint (protocol)
open StringOpening (verify)
open StringHiding (Hiding)
open LengthNormalization (Secure)
open SharedOpeningProgram (Hardware)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

/-- For every string and every choice of the parties' local random tapes,
the verifier accepts all honest coordinate openings together. -/
def Correct (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  ∀ n (b : Bits (m n)) (s : Fin (m n) → Bits (P.senderCoins n))
    (r : Fin (m n) → Bits (P.receiverCoins n)),
    let t := fun i => P.honestTranscript n (b i) (s i) (r i)
    verify P n t b (fun i => P.openBit n (b i) (s i) (t i)) = true

/-- For each fixed uniform sender, the absolute value of the signed gap
averaged over the entire commitment experiment is negligible. -/
def Binding (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  ∀ A : Sender m, Uniform A → Negligible (fun n => ENNReal.ofReal |gap P A n|)

variable {P : BitProtocol} {m : ℕ → ℕ}

/-- Every polynomial with natural coefficients is an admissible public
length. The program is fixed once the polynomial has been chosen. -/
theorem polynomial_length (p : Polynomial ℕ) : Generated (fun n => p.eval n) := by
  have room := ArgumentImplementationJobs.unary_room id
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact WordAlgorithmJoin.plus room hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact WordAlgorithmMul.times room (WordAlgorithmJoin.number room a)
      (WordAlgorithmMul.power room TerminalCircuitOutput.clock k)

/-- The experiment for an empty message has zero gap even without
a computational assumption on its sender. -/
theorem empty_gap (P : BitProtocol) (A : Sender m) (n : ℕ) (empty : m n = 0) :
    gap P A n = 0 := by
  have eq : average P A n false = average P A n true := by
    funext i
    have out : ¬ i.val < m n := by omega
    rw [average,average,dite_eq_right out,dite_eq_right out]
  have h := avg_gap P A n
  rw [eq,sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

/-- The padding loss is uniformly bounded, including zero length. -/
theorem padding_bounds (l : ℕ) :
    l + 1 ≤ 2 ^ indexWidth l ∧ 2 ^ indexWidth l ≤ 2 * (l + 1) :=
  ⟨Nat.le_pow_clog Nat.one_lt_two (l + 1),
    ShiftedTargetHash.paddedSize_le_twice (Nat.succ_pos l)⟩

/-- One hardware sender works for all security parameters. Its signed bit
gap is exactly the string gap divided by the size of the padded index set.
Generating `m` lets the sender identify padding and simulate the suffix. -/
theorem exists_bit_sender_with_scaled_gap (ok : Public P) (M : Generated m) (A : Sender m) (a : Uniform A) :
    ∃ B : Hardware, ∀ n,
      (execution.openingTest P B n).signedGap P n =
        ((2^indexWidth (m n) : ℕ) : ℝ)⁻¹ * gap P A n := by
  obtain ⟨B,k,_,runs⟩ := compile_sampled_sender ok a M
  refine ⟨B,?_⟩
  intro n
  obtain ⟨seed,H⟩ := runs n
  exact realized_gap P A n B (k n) seed a H (ok.positive n)

theorem binding (ok : Public P) (M : Generated m) (single : CollapseBinding execution P) :
    Binding P m := by
  intro A a
  obtain ⟨B,h⟩ := exists_bit_sender_with_scaled_gap ok M A a
  have bound := single B
  simp only [h] at bound
  exact restore M (gap P A) bound

/-- Sequential composition for a generated session count. Correctness is
pointwise, hiding uses the polynomial bound on the count, and the binding
reduction computes the count to simulate the other sessions. -/
theorem security_of_bit_commitment (ok : Public P) (M : Generated m)
    (correct : PerfectlyCorrect P) (hide : StatisticallyHiding execution P)
    (bind : CollapseBinding execution P) :
    Correct P m ∧ Hiding P m ∧ Binding P m :=
  ⟨fun n b s r => StringOpening.perfect correct n b s r,
   StringHiding.hiding (P := P) (length_poly M) hide, binding ok M bind⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d}

/-- The bit protocol fixed by the one-way function can be reused for every
public length produced by a clocked uniform classical program. -/
theorem security_of_generated_length (hf : Secure f) (M : Generated m) :
    Correct (protocol hf) m ∧ Hiding (protocol hf) m ∧ Binding (protocol hf) m := by
  obtain ⟨_,correct,hide,bind⟩ := FixedExecution.commitment hf
  exact security_of_bit_commitment (public_protocol hf) M correct hide bind

end
end OwfCommit.StringCommitment
