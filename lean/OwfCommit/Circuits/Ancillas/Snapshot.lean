import OwfCommit.Circuits.Ancillas.Simple

/-!
# Uniform extraction of a clocked call with fresh qubits

An accepted packet determines the temporary width and all forward
instructions. A rejected packet uses zero qubits, has no instructions
and returns no report. The reader handles both cases within one clock,
including timeouts of the original observer.
-/
namespace OwfCommit.FreshAncilla.Simple

open SharedOpeningProgram (Hardware adaptive adaptive_size guarded)
open GateStreamPaddingOpening (load adaptive_eq Loaded)
open VerifierInputLoad (env enabled gatesOf instructions commands describe Description)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (byBit)
open GateArithmeticPacket (cat)
open WordAlgorithmTotal (output)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable (M : Hardware)

section Call
variable (n q : ℕ) (z : Message)

theorem snapshot_work :
    (snapshot M n q z).work = env (adaptive M n (2^q) z) := by
  rw [snapshot,adaptive_eq]
  cases load M n (2^q) z with
  | none => rfl
  | some L =>
    change L.block.qubits-q = L.word.env
    rw [L.word_env,Nat.clog_pow _ _ Nat.one_lt_two]

private theorem cast_steps {a b : ℕ} (e : a = b) (l : Steps a) :
    (e ▸ l : Steps b).map rawStep = l.map rawStep := by
  subst b
  rfl

theorem snapshot_raw :
    (snapshot M n q z).gates.map rawStep = gatesOf (adaptive M n (2^q) z) := by
  rw [snapshot,adaptive_eq]
  cases load M n (2^q) z with
  | none => rfl
  | some L =>
    change ((Nat.add_sub_of_le (fit L)).symm ▸ L.block.forward :
      Steps (q + (L.block.qubits-q))).map rawStep = instructions L.word
    rw [cast_steps,commands]
    rfl

theorem snapshot_report :
    ∀ b : Bits (snapshot M n q z).work,
      (snapshot M n q z).answer b =
        if enabled (adaptive M n (2^q) z) then
          output ((guarded M.observer).run n (true :: (z ++ List.ofFn b)))
        else [] := by
  unfold snapshot
  rw [adaptive_eq]
  cases load M n (2^q) z with
  | none => intro b; rfl
  | some L =>
    intro b
    exact CircuitModel.observed (guarded M.observer) n (true :: (z ++ List.ofFn b))

theorem snapshot_size_le :
    (snapshot M n q z).work + (snapshot M n q z).gates.length ≤ M.gates.fuel n := by
  rw [← List.length_map (f := rawStep),snapshot_raw,snapshot_work]
  cases a : adaptive M n (2^q) z with
  | none => exact Nat.zero_le _
  | some V =>
    change V.env + (instructions V).length ≤ _
    rw [instructions,List.length_map]
    exact adaptive_size M n (2^q) z a

theorem snapshot_work_le : (snapshot M n q z).work ≤ M.gates.fuel n :=
  (Nat.le_add_right _ _).trans (snapshot_size_le M n q z)

end Call

variable {X : Type} {r n q : X → ℕ} {u z : X → Message}
    (F : Fits r u) (N : Computes r u (digits n)) (Q : Computes r u (digits q))
    (Z : Computes r u z)

include F N Q Z

private theorem snapshot_description :
    Description r u (fun x => adaptive M (n x) (2^q x) (z x)) := by
  apply describe M F Z N (d := fun x => 2^q x)
  · intro x
    rw [Nat.clog_pow _ _ Nat.one_lt_two]
  · simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using Q

theorem snapshot_space :
    Computes r u (digits fun x => (snapshot M (n x) (q x) (z x)).work) := by
  simp only [snapshot_work]
  exact (snapshot_description M F N Q Z).space

theorem snapshot_steps :
    Commands r u (fun x => (snapshot M (n x) (q x) (z x)).gates.map rawStep) := by
  simp only [snapshot_raw]
  exact (snapshot_description M F N Q Z).steps

theorem snapshot_answer {h : ∀ x, Bits (snapshot M (n x) (q x) (z x)).work}
    (W : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (fun x => (snapshot M (n x) (q x) (z x)).answer (h x)) := by
  have obs := (WordAlgorithmTotal.machine F (guarded M.observer)
    (cat F (literal F [true]) (cat F Z W)) N).2.1
  apply (byBit F (snapshot_description M F N Q Z).ready obs (literal F [])).output
  intro x
  exact (snapshot_report M (n x) (q x) (z x) (h x)).symm

end OwfCommit.FreshAncilla.Simple
