import OwfCommit.Circuits.Ancillas.CoinUniform
import OwfCommit.Circuits.Ancillas.Install
import OwfCommit.Circuits.Participants.RoundSize

/-!
# A verifier that needs one temporary qubit at private dimension one

For a zero-width private register the verifier tosses a fair coin. For wider
inputs the work qubit remains in the zero state. The printer obtains the
private width from the request. The same observer reads the last bit in both
cases.
-/
namespace OwfCommit.FreshAncilla.Coin

open ClassicalInteraction ProverInstruments
open AdaptiveVerifierQuery (Query)
open AdaptiveVerifier (Source Input input size width fits Active active_iff limit)
open CircuitDefer (Program Valid selected)
open CircuitContinuation (Equivalent Matches idle)
open CircuitFeedforward (encode poly_iff)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPair (pack)
open WordAlgorithmRelease (literal)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3000

def routine : (m : ℕ) → Program (m+1) 0
  | 0 => toss
  | _+1 => []

theorem routine_valid (m : ℕ) : Valid (routine m) := by
  cases m
  · exact valid
  · simp [routine,Valid]

theorem routine_bytes (m : ℕ) :
    encode (routine m) =
      if 0 < m then pack (m+1) (pack 0 (pack 0 [])) else encode toss := by
  cases m <;> rfl

theorem routine_generated (c k : ℕ) :
    Generated (size (c := c) (k := k)) input (q := width) (w := fun _ => 1)
      (s := fun _ => 0) (fun x => routine (width x)) (fun _ => observer) := by
  have F := fits c k
  refine ⟨(poly_iff F).mpr ?_,(generated F).2⟩
  have W : Computes (size (c := c) (k := k)) input (digits width) := by
    apply CircuitRoundSize.query_qubits (q := fun x : Input c k => x.val)
      (tail := fun _ => []) F
    exact (identity _ _).output (by intro x; simp [input])
  have bytes := WordAlgorithmPair.mk F (plus F W (number F 1))
    (literal F (pack 0 (pack 0 [])))
  apply (WordAlgorithmCompare.selectWord F W bytes (literal F (encode toss))).output
  exact fun x => (routine_bytes (width x)).symm

def family (c k : ℕ) : FreshAncilla.Family where
  coefficient := c
  degree := k
  work := fun _ => 1
  records := fun _ => 0
  program x := routine (width x)
  valid x := routine_valid (width x)
  output := fun _ => observer
  generated := routine_generated c k

/-- A challenge query with the complete three-vertex graph, the initial
round, no previous messages, and a one-dimensional private register. -/
def challenge (n : ℕ) : Query :=
  ⟨⟨n,3,fun _ => true,1,⟨0,Nat.le_max_left 1 _⟩⟩,fun _ => [],none,.challenge⟩

theorem challenge_act {c k n : ℕ}
    (h : (challenge n).encode.length ≤ limit c k (challenge n).round.size) :
    (family c k).act (challenge n) = coin := by
  have active : Active c k (challenge n) := (active_iff _ _ _).mpr ⟨h,rfl⟩
  refine (Family.active (family c k) ⟨challenge n,active⟩).trans ?_
  change action (q := 0) (w := 1) toss valid (decodeReport ∘ observer) = coin
  rw [decode]
  rfl

theorem not_idle : ¬ Equivalent coin (idle 1) := by
  intro h
  have same := h.selected (picks true) (1 : JointOperator 1 1)
  rw [fair] at same
  have miss (i : Fin (idle 1).outcomes) : picks true ((idle 1).report i) = false := by
    change picks true none = false
    simp [picks,label]
  simp only [selected,miss,Bool.false_eq_true,ite_false,Finset.sum_const_zero] at same
  have e := congrArg (fun M : JointOperator 1 1 => M (0,0) (0,0)) same
  norm_num at e

theorem old_challenge (A : Source) (n : ℕ) :
    ¬ Equivalent coin (A.act (challenge n)) := by
  by_cases h : Active A.coefficient A.degree (challenge n)
  · let x : A.Domain := ⟨challenge n,h⟩
    rw [Source.act,dite_eq_left h]
    exact separation (A.program x) (A.valid x) (decodeReport ∘ A.output x)
  · rw [Source.act,dite_eq_right h]
    exact not_idle

theorem mismatch {c k n : ℕ}
    (h : (challenge n).encode.length ≤ limit c k (challenge n).round.size)
    (A : AdaptiveVerifier.Family) :
    ¬ Matches A.verifier (family c k).target.denote := by
  intro H
  apply old_challenge A.toSource n
  rw [← challenge_act h]
  exact Equivalent.trans ((family c k).target_matches (challenge n))
    (Equivalent.symm (H (challenge n)))

/--
The fixed graph and empty history have constant encoding overhead. A
quadratic bound covers the varying round field and its frame delimiter.
-/
def coefficient := (challenge 0).encode.length + 32

theorem challenge_fits (n : ℕ) :
    (challenge n).encode.length ≤ limit coefficient 2 (challenge n).round.size := by
  have parts :
      (challenge n).encode.length + 2*(RoundInput.input (challenge 0).round).length =
      (challenge 0).encode.length + 2*(RoundInput.input (challenge n).round).length := by
    simp only [Query.encode,List.length_append,GraphWire.frame_length,challenge]
    omega
  have len : (RoundInput.input (challenge n).round).length ≤
      16 * ((challenge n).round.size + 1)^2 :=
    (RoundInput.input_length_le (challenge n).round).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  have base : (challenge 0).encode.length ≤
      (challenge 0).encode.length * ((challenge n).round.size+1)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  rw [limit,coefficient,Nat.add_mul]
  omega

def verifierFamily := family coefficient 2

theorem challenge_exact (n : ℕ) : verifierFamily.act (challenge n) = coin :=
  challenge_act (challenge_fits n)

/-- Every implementation matching the verifier is separated at each
challenge, independently of how the implementation is compiled. -/
theorem excludes {I : CircuitModel.Interface} (H : Matches verifierFamily.verifier I)
    (A : Source) (n : ℕ) :
    ¬ Equivalent (I.act (challenge n).round.size 1 (challenge n).encode)
      (A.act (challenge n)) := by
  intro E
  apply old_challenge A n
  rw [← challenge_exact n]
  exact Equivalent.trans (H (challenge n)) E

theorem implemented_fair {I : CircuitModel.Interface} (H : Matches verifierFamily.verifier I)
    (n : ℕ) (b : Bool) {r : ℕ} (ρ : JointOperator 1 r) :
    selected (I.act (challenge n).round.size 1 (challenge n).encode) (picks b) ρ =
      (1/2 : ℂ) • ρ := by
  have e : Equivalent (verifierFamily.act (challenge n))
      (I.act (challenge n).round.size 1 (challenge n).encode) := H (challenge n)
  rw [challenge_exact] at e
  exact (e.selected (picks b) ρ).symm.trans (fair b ρ)

/--
A single uniform verifier realizes the fair-bit action on every challenge
in this family. No verifier without temporary qubits agrees with its
implementation on every query.
-/
theorem strict_family :
    ∃ V : FreshAncilla.Family, Matches V.verifier V.target.denote ∧
      (∀ n, V.act (challenge n) = coin) ∧
      ∀ A : AdaptiveVerifier.Family, ¬ Matches A.verifier V.target.denote :=
  ⟨verifierFamily,verifierFamily.target_matches,challenge_exact,mismatch (challenge_fits 1)⟩

end
end OwfCommit.FreshAncilla.Coin
