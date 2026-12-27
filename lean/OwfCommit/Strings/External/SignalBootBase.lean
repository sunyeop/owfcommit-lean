import OwfCommit.Strings.External.SignalBase

/-! The signal is present in the initial private control before any session.
The independent draw of a test index follows the signal draw. -/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Index indexWidth space many sessionSteps emit ticks)
open ProverInitializationScript (Script)
open ProverInitializationSend (Reply)
open ProverInitializationCoins (fair)
open FiniteGateSet (basis)
open ArgumentImplementationPad (extend)
open NPStreamRounds (pair)
open SharedOpening (blankState)

noncomputable section

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (n : ℕ)

local notation "S" => Script (2^A.width n) (space P A n)

def before (s : Index U n) (i : ℕ) : S Reply :=
  if i < U n then
    ((many P A n (row A n s.val) i).limit (i * sessionSteps P n)).bind (U n * sessionSteps P n)
      (emit P A n i)
  else Script.pure none

def bootAt (s : Index U n) : S Reply :=
  (fair _ _ (indexWidth (U n))).bind 1 fun x => before P A n s (basis _ x).val

def startAt (s : Index U n) (k : ℕ) :=
  (((bootAt P A n s).run (ticks P n U) (blankState 0)).map (NPStreamRounds.read pair)).map
    (Option.map fun (w,c,ρ) => (w,c,extend (A.width n) k ρ))

def boot : S Reply :=
  (fair _ _ (indexWidth (U n))).bind 1 fun z => bootAt P A n (basis _ z)

end
end OwfCommit.PublicLength
