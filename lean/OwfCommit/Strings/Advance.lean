import OwfCommit.Strings.First
import OwfCommit.Strings.Reach

/-! The selected session sends to the external receiver. At each round
the rest of the controller continues on the measured private state. -/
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

open NativeSenderOpening (Position process reply endTest)
open PrefixExecution (Process)
open NPStreamRounds (read pair)
open FiniteGateSet (basis)

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)
local notation "F₀" => process C₀ P n L₀

def window (a : Uniform A) (j : ℕ) (i : Fin (m n)) (x : Result A n) (r : Tape P n)
    (y : Result A n) (hx : x ∈ (pastLaw P A n i.val).support)
    (hy : y ∈ (current P A n j x r).support) : Cut P A n j := by
  have init : Legal P A n initial := ⟨by simp [Traffic,initial],Nat.zero_le _⟩
  have h := many_reach a n initial i.val (blankState 0) x init hx
  have g := rounds_reach a n x.1.1 r x.1.2 j x.2 y h.2.1.2 hy
  exact ⟨i,(x.1.1,y.1.2),y.1.1,by simpa [initial] using h.1,g.1,⟨h.2.1.1,g.2.2⟩,g.2.1⟩

variable (a : Uniform A) (H : Implements P A n B k seed)

include a H in
theorem route_next (j : ℕ) (pos : 0 < j) (lt : j < P.rounds n)
    (i : Fin (m n)) (x : Result A n) (hx : x ∈ (pastLaw P A n i.val).support) (r : Tape P n) :
    (routed P A n B k seed j i x r).bind ((F₀).advance j) =
      routed P A n B k seed (j+1) i x r := by
  rw [routed,PMF.bind_map,routed,current_next,PMF.map_bind]
  apply join_congr
  intro y hy
  let q := window P A n a j i x r y hx hy
  change (((C₀).send j q.t q.bytes).run (extend (A.width n) k y.2)).map
    (reply C₀ P n L₀ ⟨r,q.t,q.bytes,extend (A.width n) k y.2⟩) = _
  rw [H.send q pos lt,step,PMF.map_comp,PMF.map_comp]
  rfl

include a H in
theorem positions_next (j : ℕ) (pos : 0 < j) (lt : j < P.rounds n) :
    (allPositions P A n B k seed j).bind ((F₀).advance j) =
      allPositions P A n B k seed (j+1) := by
  rw [allPositions,PMF.bind_bind,allPositions]
  apply congrArg (PMF.bind _)
  funext i
  by_cases hi : i.val < m n
  · rw [onePosition,dite_eq_left hi,onePosition,dite_eq_left hi,PMF.bind_bind]
    apply join_congr
    intro x hx
    rw [PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun r =>
      route_next P A n B k seed a H j pos lt ⟨i.val,hi⟩ x hx r)
  · rw [onePosition,dite_eq_right hi,onePosition,dite_eq_right hi,PMF.pure_bind]
    rfl

include a H in
theorem positions_run (j : ℕ) (pos : 0 < j) (le : j ≤ P.rounds n) :
    (F₀).run j = allPositions P A n B k seed j := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      exact first_round P A n B k seed H
    have live : 0 < j := Nat.pos_of_ne_zero hj
    rw [Process.run,ih live (Nat.le_of_succ_le le)]
    exact positions_next P A n B k seed a H j live le

end
end OwfCommit.StringCommitment
