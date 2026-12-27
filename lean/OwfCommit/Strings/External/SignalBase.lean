import OwfCommit.Strings.External.SessionCompile

/-!
# Public inputs in the sampled-position reduction

The reduction samples an integer and initializes the classical control
word with that many ones, truncated to the declared capacity. The security
experiment itself receives its input in full. Reserving enough capacity
makes the two initializations agree for every input in the stated range.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Result Row Index batch Legal Traffic)
open StackProgramUnary (ones)
open SharedOpening (blankState)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (n : ℕ)

/-- Initial transcript and bounded unary control word for the reduction. -/
def row (s : ℕ) : Row := ([],ones (min s (A.cap n)))

theorem legal (s : ℕ) : Legal P A n (row A n s) := by
  simp [Legal,Traffic,row,ones]

/-- If the public word fits, the reduction passes it unchanged. -/
theorem exact_input (s : ℕ) (fits : s ≤ A.cap n) :
    row A n s = ([],ones s) := by
  rw [row,min_eq_left fits]

def pastLaw (s : Index U n) (i : ℕ) : PMF (Result A n) :=
  batch P A n i (row A n s.val,blankState 0)

end
end OwfCommit.PublicLength
