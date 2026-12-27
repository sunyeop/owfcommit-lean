import OwfCommit.Strings.Model

/-! Each step in the initial string script fits the shared workspace. -/
namespace OwfCommit.StringCommitment

open ProverInitializationScript (Script)
open ProverInitializationWord (gate_count)

noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}

theorem issue_valid (a : Uniform A) (n : ℕ) (t : Transcript) (c : Message) :
    (issue P A n t c).Valid := by
  have le : A.cap n ≤ space P A n := by unfold space; omega
  apply Script.valid_call
  · intro i
    rfl
  · exact (a.env n t c).trans le
  · exact (gate_count (A.width n) (A.send n t c).env (A.send n t c).steps).le.trans
      ((a.steps n t c).trans le)

theorem rounds_valid (a : Uniform A) (n : ℕ) (t : Transcript)
    (r : Bits (P.receiverCoins n)) (x : Row) (l : ℕ) :
    (rounds P A n t r x l).Valid := by
  apply Script.valid_loop
  intro i _ y
  exact (issue_valid (P := P) a n (t ++ y.1) y.2).map _

theorem session_valid (a : Uniform A) (n i : ℕ) (x : Row) :
    (session P A n i x).Valid := by
  have le : P.receiverCoins n ≤ space P A n := by unfold space; omega
  apply (ProverInitializationCoins.valid (A.width n) _ _ le).bind
  intro r
  exact (rounds_valid (P := P) a n x.1 r ([],x.2) (P.rounds n)).map _

theorem many_valid (a : Uniform A) (n : ℕ) (x : Row) (l : ℕ) :
    (many P A n x l).Valid := by
  apply Script.valid_loop
  exact fun i _ y => session_valid a n i y

theorem emit_valid (a : Uniform A) (n j : ℕ) (x : Row) :
    (emit P A n j x).Valid :=
  (issue_valid (P := P) a n x.1 x.2).map _

theorem before_valid (a : Uniform A) (n i : ℕ) : (simulatePrefixAndSend P A n i).Valid := by
  unfold simulatePrefixAndSend
  split
  · exact ((many_valid (P := P) a n initial i).limit _).bind _ (emit_valid a n i)
  · exact Script.valid_pure _

theorem boot_valid (a : Uniform A) (n : ℕ) : (samplePositionAndSend P A n).Valid := by
  have le : indexWidth (m n) ≤ space P A n := Nat.le_add_left _ _
  apply (ProverInitializationCoins.valid (A.width n) _ _ le).bind
  exact fun _ => before_valid a n _

end
end OwfCommit.StringCommitment
