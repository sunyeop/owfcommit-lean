import OwfCommit.Strings.External.SignalBase

/-!
# Enlarging the classical control capacity

Every measured call has room for the entire environment at either
capacity. Increasing the capacity therefore preserves the distribution
of every batch of sessions from a common initial state. This equality
even holds when the initial word exceeds the smaller capacity.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Uniform Generated Result Memory Tape Index space issue current
  current_next session session_run sessionSteps batch batch_succ committed initial)
open StackProgramUnary (ones)
open SharedOpening (blankState)
open ProverInitializationScript (Script)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable (P : BitProtocol) {m : ℕ → ℕ}

/-- Reserve room for a public word by increasing only the declared bound
on classical control. -/
def widen (A : Sender m) (U : ℕ → ℕ) : Sender m :=
  { A with cap := fun n => A.cap n + U n }

theorem widen_uniform {U : ℕ → ℕ} {A : Sender m} (a : Uniform A) (M : Generated U) :
    Uniform (widen A U) where
  width := a.width
  cap := WordAlgorithmJoin.plus (ArgumentImplementationJobs.unary_room id) a.cap M
  env n h c := (a.env n h c).trans (Nat.le_add_right _ _)
  steps n h c := (a.steps n h c).trans (Nat.le_add_right _ _)
  length n h c i := ⟨(a.length n h c i).1.trans (Nat.le_add_right _ _),
    (a.length n h c i).2.trans (Nat.le_add_right _ _)⟩
  send := a.send
  report := a.report
  prepare := a.prepare
  read := a.read
  opening := a.opening
  accept := a.accept

variable (A : Sender m) (U : ℕ → ℕ)

theorem widen_row (n s : ℕ) (fits : s ≤ U n) :
    row (widen A U) n s = ([],ones s) :=
  exact_input (widen A U) n s (fits.trans (Nat.le_add_left _ _))

theorem widen_issue (n : ℕ) (t : Transcript) (c : Message) (ρ : Memory A n)
    (fit : (A.send n t c).env ≤ A.cap n) :
    (issue P (widen A U) n t c).run 1 ρ = (issue P A n t c).run 1 ρ := by
  have small : (A.send n t c).word.env ≤ space P A n :=
    fit.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have large : (A.send n t c).word.env ≤ space P (widen A U) n :=
    (fit.trans (Nat.le_add_right _ (U n))).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  change (Script.call (space P (widen A U) n) (A.send n t c).word
    (A.report n t c)).run 1 ρ =
    (Script.call (space P A n) (A.send n t c).word (A.report n t c)).run 1 ρ
  exact (Script.call_run _ _ large ρ).trans (Script.call_run _ _ small ρ).symm

theorem widen_current (n j : ℕ) (x : Result A n) (r : Tape P n)
    (fit : ∀ t c, (A.send n t c).env ≤ A.cap n) :
    current P (widen A U) n j x r = current P A n j x r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [current_next,current_next,ih]
    apply congrArg (PMF.bind _)
    funext y
    rw [widen_issue P A U n _ _ _ (fit _ _)]
    rfl

theorem widen_session (n : ℕ) (x : Result A n)
    (fit : ∀ t c, (A.send n t c).env ≤ A.cap n) :
    (session P (widen A U) n 0 x.1).run (sessionSteps P n) x.2 =
      (session P A n 0 x.1).run (sessionSteps P n) x.2 := by
  rw [session_run P (widen A U) n x,session_run P A n x]
  apply congrArg (PMF.bind _)
  funext r
  rw [widen_current P A U n _ x r fit]
  rfl

theorem widen_batch_of_env (n l : ℕ) (z : Result A n)
    (fit : ∀ t c, (A.send n t c).env ≤ A.cap n) :
    batch P (widen A U) n l z = batch P A n l z := by
  induction l with
  | zero => rw [batch,batch,Nat.zero_mul]; rfl
  | succ l ih =>
    rw [batch_succ,batch_succ,ih]
    apply congrArg (PMF.bind _)
    funext x
    exact widen_session P A U n x fit

theorem widen_batch (n l : ℕ) (z : Result A n) (a : Uniform A) :
    batch P (widen A U) n l z = batch P A n l z :=
  widen_batch_of_env P A U n l z (a.env n)

/-- The supplied signal is used literally on every in-range input. -/
theorem widen_pastLaw (n : ℕ) (s : Index m n) (l : ℕ) (a : Uniform A)
    (fits : s.val ≤ U n) :
    pastLaw P (widen A U) n s l = batch P A n l (([],ones s.val),blankState 0) := by
  rw [pastLaw,widen_row A U n s.val fits,widen_batch P A U n l _ a]

theorem widen_committed (n : ℕ) (a : Uniform A) :
    committed P (widen A U) n = committed P A n :=
  widen_batch P A U n (m n) (initial,blankState 0) a

theorem widen_gap (n : ℕ) (a : Uniform A) :
    StringCommitment.gap P (widen A U) n = StringCommitment.gap P A n := by
  rw [StringCommitment.gap,StringCommitment.gap,widen_committed P A U n a]
  rfl

end
end OwfCommit.PublicLength
