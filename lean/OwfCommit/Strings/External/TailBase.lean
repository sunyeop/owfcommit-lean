import OwfCommit.Strings.Split
import OwfCommit.Strings.BeginData

/-!
# Choosing the length after the selected interaction

A fresh random tape determines how many sessions to simulate after the
external session. Clamp the decoded count so the selected position is
always included. The opening test receives both the chosen count and the
final transcript and control word.
-/
namespace OwfCommit.LengthTail

open StringCommitment (Sender Row Memory Uniform Public Generated indexWidth space sessionSteps many batch
  many_valid cost_code)
open ProverInitializationScript (Script)
open ProverInitializationCoins (fair)
open FiniteGateSet (basis)
open WordAlgorithmCalc (Fits)
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2500

/-- Admissible counts for zero-based position `i` and upper bound `u`. -/
abbrev Length (u i : ℕ) := {l : ℕ // i < l ∧ l ≤ u}

/-- Restrict the decoded count to the interval from `i + 1` to `u`. -/
def clamp {u : ℕ} (i : Fin u) (j : ℕ) : Length u i.val :=
  ⟨min u (max (i.val+1) j),by omega⟩

def choose {u : ℕ} (i : Fin u) (z : Bits (indexWidth u)) : Length u i.val :=
  clamp i (basis _ z).val

theorem clamp_eq {u : ℕ} (i : Fin u) (l : Length u i.val) : clamp i l.val = l := by
  apply Subtype.ext
  change min u (max (i.val+1) l.val) = l.val
  have := l.property
  omega

/-- Every admissible count has at least one preimage. The count need not
be uniformly distributed after clamping. -/
theorem choose_surjective {u : ℕ} (i : Fin u) : Function.Surjective (choose i) := by
  intro l
  have h : l.val < 2^indexWidth u :=
    lt_of_lt_of_le (Nat.lt_succ_of_le l.property.2) (Nat.le_pow_clog Nat.one_lt_two (u+1))
  refine ⟨(basis _).symm ⟨l.val,h⟩,?_⟩
  rw [choose,Equiv.apply_symm_apply]
  exact clamp_eq i l

def ticks (P : BitProtocol) (U : ℕ → ℕ) (n : ℕ) := 1 + U n * sessionSteps P n

theorem ticks_code {P : BitProtocol} {U : ℕ → ℕ} (ok : Public P) (M : Generated U) :
    Generated (ticks P U) := by
  have F : Fits id GateStream.unary := ArgumentImplementationJobs.unary_room id
  exact plus F (number F 1) (times F M (cost_code ok))

variable (P : BitProtocol) {U : ℕ → ℕ} (A : Sender U) (n : ℕ) (i : Fin (U n)) (x : Row)

/-- Starting just after session `i`, simulate the remaining sessions
using their exact clock allowance and retain the chosen total count. -/
def stage (l : Length (U n) i.val) :
    Script (2^A.width n) (space P A n) (Length (U n) i.val × Row) :=
  ((many P A n x (l.val - (i.val+1))).limit ((l.val - (i.val+1))*sessionSteps P n)).map
    (fun y => (l,y))

def tail : Script (2^A.width n) (space P A n) (Length (U n) i.val × Row) :=
  (fair (A.width n) (space P A n) (indexWidth (U n))).bind 1
    (fun z => stage P A n i x (choose i z))

theorem tail_valid {P : BitProtocol} {A : Sender U} (a : Uniform A) (n : ℕ)
    (i : Fin (U n)) (x : Row) : (tail P A n i x).Valid := by
  have le : indexWidth (U n) ≤ space P A n := Nat.le_add_left _ _
  apply (ProverInitializationCoins.valid (A.width n) _ _ le).bind
  intro z
  exact ((many_valid (P := P) a n x _).limit _).map _

theorem stage_run (l : Length (U n) i.val) (ρ : Memory A n) :
    (stage P A n i x l).run (U n * sessionSteps P n) ρ =
      (batch P A n (l.val-(i.val+1)) (x,ρ)).map (fun y => ((l,y.1),y.2)) := by
  have le : l.val-(i.val+1) ≤ U n := (Nat.sub_le ..).trans l.property.2
  rw [stage,Script.map_run,Script.limit_run _ (Nat.mul_le_mul_right _ le)]
  rfl

theorem tail_run (ρ : Memory A n) :
    (tail P A n i x).run (ticks P U n) ρ =
      (PMF.uniformOfFintype (Bits (indexWidth (U n)))).bind fun z =>
        let l := choose i z
        (batch P A n (l.val-(i.val+1)) (x,ρ)).map (fun y => ((l,y.1),y.2)) := by
  have le : indexWidth (U n) ≤ space P A n := Nat.le_add_left _ _
  rw [tail,ticks,Script.bind_run,ProverInitializationCoins.run _ _ _ le,PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun z => stage_run P A n i x (choose i z) ρ)

end
end OwfCommit.LengthTail
