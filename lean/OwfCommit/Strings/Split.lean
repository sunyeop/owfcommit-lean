import OwfCommit.Strings.Cut
import OwfCommit.Opening.TerminalCircuit.Paths

/-! Splitting a sequential execution at a designated session preserves
the joint law of all messages and the conditional private state. -/
namespace OwfCommit.StringCommitment

open ProverInitializationScript (Script)
open SharedOpening (blankState)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open ArgumentImplementationPad (extend)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)

/-- Distribution after `l` complete sessions from a specified classical
row and private quantum state. -/
def batch (l : ℕ) (z : Result A n) : PMF (Result A n) :=
  (many P A n z.1 l).run (l * sessionSteps P n) z.2

def pastLaw (i : ℕ) := batch P A n i (initial,blankState 0)

abbrev Tape := Bits (P.receiverCoins n)

def coins := PMF.uniformOfFintype (Tape P n)

def current (j : ℕ) (x : Result A n) (r : Tape P n) : PMF (Result A n) :=
  (rounds P A n x.1.1 r ([],x.1.2) j).run j x.2

def catRow (x y : Result A n) : Result A n :=
  ((x.1.1 ++ y.1.1,y.1.2),y.2)

def tailLaw (i : ℕ) (x y : Result A n) :=
  batch P A n (m n - (i+1)) (catRow A n x y)

theorem batch_succ (l : ℕ) (z : Result A n) :
    batch P A n (l+1) z =
      (batch P A n l z).bind (fun y => (session P A n 0 y.1).run (sessionSteps P n) y.2) :=
  Script.loop_run_succ ..

theorem batch_add (i j : ℕ) (z : Result A n) :
    batch P A n (i+j) z = (batch P A n i z).bind (batch P A n j) := by
  induction j with
  | zero =>
    have h : batch P A n 0 = PMF.pure := funext fun _ => Script.loop_run_zero ..
    rw [Nat.add_zero,h,PMF.bind_pure]
  | succ j ih =>
    rw [← Nat.add_assoc,batch_succ,ih,PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun x => (batch_succ P A n j x).symm)

theorem session_run (x : Result A n) :
    (session P A n 0 x.1).run (sessionSteps P n) x.2 =
      (coins P n).bind (fun r => (current P A n (P.rounds n) x r).map (catRow A n x)) := by
  have le : P.receiverCoins n ≤ space P A n := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  rw [session,sessionSteps,Script.bind_run,ProverInitializationCoins.run _ _ _ le,PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun r => Script.map_run ..)

/-- Factor the full commitment distribution at any real position. The
receiver's tape for that session is fresh, while the suffix starts from
the state produced by the selected interaction. -/
theorem committed_split (i : Fin (m n)) :
    committed P A n = (pastLaw P A n i.val).bind fun x =>
      (coins P n).bind fun r =>
        (current P A n (P.rounds n) x r).bind (tailLaw P A n i.val x) := by
  let z : Result A n := (initial,blankState 0)
  change batch P A n (m n) z = _
  have eq : batch P A n (m n) z = batch P A n (i.val+1 + (m n - (i.val+1))) z :=
    congrArg (fun s => batch P A n s z) (Nat.add_sub_of_le i.isLt).symm
  rw [eq,batch_add,batch_succ,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [session_run,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.bind_map]
  rfl

theorem current_next (j : ℕ) (x : Result A n) (r : Tape P n) :
    current P A n (j+1) x r =
      (current P A n j x r).bind fun y =>
        ((issue P A n (x.1.1 ++ y.1.1) y.1.2).run 1 y.2).map fun z =>
          (add P n r y.1.1 z.1,z.2) := by
  have e := Script.loop_run_succ 1 (turn P A n x.1.1 r) ([],x.1.2) j x.2
  simp only [Nat.mul_one,turn,Script.map_run] at e
  exact e

theorem join_congr {X Y : Type} (μ : PMF X) (f g : X → PMF Y)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  ext y
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases live : x ∈ μ.support
  · rw [h x live]
  · have hz : μ x = 0 := not_ne_iff.mp fun ne => live ((PMF.mem_support_iff _ _).mpr ne)
    rw [hz,zero_mul,zero_mul]

end
end OwfCommit.StringCommitment
