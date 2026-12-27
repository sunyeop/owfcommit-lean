import OwfCommit.Simulation.RoundSchedule.Control

/-! Relate each fixed slot to its measured verifier call. Replay uses only
the initial environment bits, ignoring the padding of the current slot. -/
namespace OwfCommit.RoundScheduleCalls

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open AdaptiveVerifierQuery (Phase Query)
open InputSizedVerifier (reclock)
open VerifierInputEndpoint (loaded observed)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad eval)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Matrix RoundScheduleControl
open private OwfCommit.AdaptiveVerifierTree.replyLabel_value from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTreeCalls
open private OwfCommit.AdaptiveVerifierProgram.replyLabel from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierProgram

variable {P : BitProtocol} {J : Round} {r : ℕ}

def issue (A : Program) (J : Round) (H : History J.h) (ph : Option Phase)
    (k : Report → Tree Bool J.d) : Tree Bool J.d :=
  match ph with
  | none => k none
  | some p =>
    let q := request J H p
    match loaded A q with
    | none => k none
    | some W => .step (slices W) fun i => k (observed A q (w := W) i)

def physical (A : Program) (J : Round) (w : Option (SharedOpening.Word J.d J.d))
    (k : Bits (slot A J) → Tree Bool J.d) : Tree Bool J.d :=
  match w with
  | none => k (fun _ => false)
  | some W => .step (slices W) fun i => k (pad (slot A J) ((basis W.env).symm i))

theorem issue_physical (A : Program) (J : Round) (H : History J.h) (ph : Option Phase)
    (k : Report → Tree Bool J.d) :
    issue A J H ph k =
      physical A J (selected (J := J) A H ph) (fun b => k (report A H ph b)) := by
  cases ph with
  | none => rfl
  | some p =>
    simp only [issue,selected,report,Option.bind_some]
    cases h : loaded A (request J H p) with
    | none => simp only [physical,RoundScheduleControl.read,h,Option.bind_none]
    | some W =>
      simp only [physical]
      apply congrArg (Tree.step (slices W))
      funext i
      exact congrArg k (read_pad A _ h i).symm

def play (A : Program) (D : Draw P J) : ℕ → State J → Tree Bool J.d
  | 0, s => .leaf (success D s)
  | n+1, s => issue A J s.saved (command D s).phase fun o => play A D n ((command D s).next o)

theorem eval_play (A : Program) (D : Draw P J) (n : ℕ)
    (hist : List (Bits (slot A J))) (ρ : JointOperator J.d r) :
    eval (build A D) n hist ρ = (play A D n (replay A D hist)).apply true ρ := by
  induction n generalizing hist ρ with
  | zero =>
    by_cases ok : success D (replay A D hist) = true <;> simp [eval,build,play,Tree.apply,ok]
  | succ n ih =>
    rw [eval,play,issue_physical]
    let s := replay A D hist
    change _ = (physical A J ((build A D).word hist) (fun b => play A D n (next A D s b))).apply true ρ
    cases h : (build A D).word hist with
    | none => simp only [physical,ih,replay_append,s]
    | some W => simp only [physical,Tree.apply,ih,replay_append,s,slices]

abbrev Same {d : ℕ} (T U : Tree Bool d) := ∀ {r : ℕ} (ρ : JointOperator d r),
  T.apply true ρ = U.apply true ρ

theorem replies (A : Program) (J : Round) (H : History J.h) (ph : Phase)
    (k : Report → Tree Bool J.d)
    (f : Option (↥(alphabet (reclock A J.size) J.n)) → Tree Bool J.d)
    (h : ∀ (o : Report) (x : Option (↥(alphabet (reclock A J.size) J.n))),
      o.map Prod.fst = x.map Subtype.val → Same (k o) (f x)) :
    Same (issue A J H (some ph) k) ((replyCall (reclock A J.size) (request J H ph)).bind f) := by
  intro r ρ
  simp only [issue,replyCall,loaded,show (request J H ph).round = J from rfl]
  cases w : load (reclock A J.size) (request J H ph) with
  | none => exact h none none rfl ρ
  | some W =>
    rw [Tree.bind,Tree.apply,Tree.apply]
    apply Finset.sum_congr rfl
    intro i _
    exact h _ _ (OwfCommit.AdaptiveVerifierTree.replyLabel_value (reclock A J.size) _ W i).symm _

theorem challenges (A : Program) (J : Round) (H : History J.h)
    (k : Report → Tree Bool J.d) (f : Option Bool → Tree Bool J.d)
    (h : ∀ o, Same (k o) (f (challengeBit o))) :
    Same (issue A J H (some .challenge) k)
      ((challengeCall (reclock A J.size) (request J H .challenge)).bind f) := by
  intro r ρ
  simp only [issue,challengeCall,loaded,show (request J H .challenge).round = J from rfl]
  cases w : load (reclock A J.size) (request J H .challenge) with
  | none => exact h none ρ
  | some W =>
    rw [Tree.bind,Tree.apply,Tree.apply]
    apply Finset.sum_congr rfl
    intro i _
    exact h _ _

theorem terminal (A : Program) (J : Round) (H : History J.h) (ph : Phase) (b : Bool) :
    issue A J H (some ph) (fun _ => .leaf b) =
      marked (terminalCall (reclock A J.size) (request J H ph)) b := by
  simp only [issue,terminalCall,loaded,marked,show (request J H ph).round = J from rfl]
  cases load (reclock A J.size) (request J H ph) <;> rfl

theorem mismatch (d : ℕ) :
    Same (.leaf false : Tree Bool d) (marked (failureCall d) false) := by
  intro r ρ
  simp [marked,failureCall,Tree.bind,Tree.apply]

end
end OwfCommit.RoundScheduleCalls
