import OwfCommit.Strings.External.BridgeBinding
import OwfCommit.Strings.Split

/-!
# Executing an externally specified number of string sessions

The length in a sender's type affects the capacity of the script label
tape. A single call recovers the complete outcome whenever that tape
fits the measured environment. This gives equality of the joint laws
of transcript, classical control, and retained quantum state for every
initial condition and every supplied number of sessions.
-/
namespace OwfCommit.LengthBatch

open LengthBridge (Response resize)
open StringCommitment (Sender Uniform Result Memory Tape Row space issue current current_next
  session session_run sessionSteps batch batch_succ initial)
open ProverInitializationScript (Script)
open SharedOpening (blankState)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 2400

variable (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (R : Response A)

/-- A local bound on the measured environment suffices. -/
def FitsAt (n : ℕ) : Prop := ∀ t c, (A.send n t c).env ≤ A.cap n

theorem issue_resize (g : ℕ → ℕ) (n : ℕ) (t : Transcript) (c : Message)
    (ρ : Memory A n) (fit : (A.send n t c).env ≤ A.cap n) :
    (issue P A n t c).run 1 ρ = (issue P (resize A R g) n t c).run 1 ρ := by
  have a : (A.send n t c).word.env ≤ space P A n :=
    fit.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have b : (A.send n t c).word.env ≤ space P (resize A R g) n :=
    fit.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  change (Script.call (space P A n) (A.send n t c).word (A.report n t c)).run 1 ρ =
    (Script.call (space P (resize A R g) n) (A.send n t c).word (A.report n t c)).run 1 ρ
  exact (Script.call_run _ _ a ρ).trans (Script.call_run _ _ b ρ).symm

theorem current_resize (g : ℕ → ℕ) (n j : ℕ) (x : Result A n) (r : Tape P n)
    (a : FitsAt A n) :
    current P A n j x r = current P (resize A R g) n j x r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [current_next,current_next,ih]
    apply congrArg (PMF.bind _)
    funext y
    rw [issue_resize P A R g n _ _ _ (a _ _)]
    rfl

theorem session_resize (g : ℕ → ℕ) (n : ℕ) (x : Result A n) (a : FitsAt A n) :
    (session P A n 0 x.1).run (sessionSteps P n) x.2 =
      (session P (resize A R g) n 0 x.1).run (sessionSteps P n) x.2 := by
  rw [session_run P A n x,session_run P (resize A R g) n x]
  apply congrArg (PMF.bind _)
  funext r
  rw [current_resize P A R g n _ x r a]
  rfl

theorem batch_resize_of_env (g : ℕ → ℕ) (n l : ℕ) (z : Result A n) (a : FitsAt A n) :
    batch P A n l z = batch P (resize A R g) n l z := by
  induction l with
  | zero => rw [batch,batch,Nat.zero_mul]; rfl
  | succ l ih =>
    rw [batch_succ,batch_succ,ih]
    apply congrArg (PMF.bind _)
    funext x
    exact session_resize P A R g n x a

/-- Neither the declared lengths nor the supplied count need agree. -/
theorem batch_resize (g : ℕ → ℕ) (n l : ℕ) (z : Result A n) (a : Uniform A) :
    batch P A n l z = batch P (resize A R g) n l z :=
  batch_resize_of_env P A R g n l z (a.env n)

/-- The two extensions may also use unrelated opening procedures. -/
theorem batch_lengths (S : Response A) (U V : ℕ → ℕ) (n l : ℕ) (z : Result A n)
    (a : FitsAt A n) :
    batch P (resize A R U) n l z = batch P (resize A S V) n l z :=
  (batch_resize_of_env P A R U n l z a).symm.trans (batch_resize_of_env P A S V n l z a)

theorem committed_of_env (U : ℕ → ℕ) (n l : ℕ) (a : FitsAt A n) :
    batch P (resize A R U) n l (initial,blankState 0) =
      StringCommitment.committed P (resize A R (fun _ => l)) n :=
  batch_lengths P A R R U (fun _ => l) n l (initial,blankState 0) a

theorem committed (U : ℕ → ℕ) (n l : ℕ) (a : Uniform A) :
    batch P (resize A R U) n l (initial,blankState 0) =
      StringCommitment.committed P (resize A R (fun _ => l)) n :=
  committed_of_env P A R U n l (a.env n)

end
end OwfCommit.LengthBatch
