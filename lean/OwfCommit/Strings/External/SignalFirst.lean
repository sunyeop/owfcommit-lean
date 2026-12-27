import OwfCommit.Strings.External.SignalBootBase
import OwfCommit.Strings.First
import OwfCommit.Strings.Reach

/-!
# First-round positions with a supplied initial signal

Fix the initial public signal throughout a run. The fresh receiver
tape is independent of the position draw and of the simulated prefix.
After the prefix, the same routing operation continues on the actual
private state and classical control. Padded positions abort.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Uniform Index Result Tape Cut Legal indexWidth space sessionSteps ticks emit
  coins choose routed current current_next many_reach rounds_reach)
open ProverInitializationScript (Script)
open SharedOpening (blankState)
open ArgumentImplementationPad (extend)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open NativeSenderOpening (Position reply)
open NPStreamRounds (read pair)
open FiniteGateSet (basis)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (n : ℕ) (s : Index U n)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)

def onePosition (j : ℕ) (i : Index U n) : PMF (Option (Position C₀ P n)) :=
  if h : i.val < U n then
    (pastLaw P A n s i.val).bind fun x =>
      (coins P n).bind (routed P A n B k seed j ⟨i.val,h⟩ x)
  else PMF.pure none

def allPositions (j : ℕ) :=
  (choose U n).bind (onePosition P A n s B k seed j)

def atStart (r : Tape P n) (i : Index U n) :=
  ((before P A n s i.val).run (U n * sessionSteps P n + 1) (blankState 0)).map fun p =>
    reply C₀ P n L₀ (NativeSenderOpening.start C₀ P n r)
      (Option.map (fun (w,c,ρ) => (w,c,extend (A.width n) k ρ)) (read pair p))

theorem atStart_mean (i : Index U n) :
    ((coins P n).bind fun r => atStart P A n s B k seed r i) =
      onePosition P A n s B k seed 1 i := by
  by_cases hi : i.val < U n
  · simp only [onePosition,atStart,before,hi,ite_true,Script.bind_run,
      Script.limit_run _ (Nat.mul_le_mul_right (sessionSteps P n) hi.le),PMF.map_bind]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext x
    apply congrArg (PMF.bind _)
    funext r
    rw [emit,Script.map_run,PMF.map_comp,routed,current_next]
    change _ = PMF.map _ ((PMF.pure (([],x.1.2),x.2) : PMF (Result A n)).bind _)
    rw [PMF.pure_bind,PMF.map_comp,List.append_nil]
    rfl
  · simp only [onePosition,atStart,before,hi,ite_false,Script.pure_run,PMF.pure_map]
    change ((coins P n).bind (fun _ => PMF.pure (none : Option (Position C₀ P n)))) = _
    simp

theorem atStart_expand (r : Tape P n) :
    (startAt P A n s k).map (reply C₀ P n L₀ (NativeSenderOpening.start C₀ P n r)) =
      (choose U n).bind (atStart P A n s B k seed r) := by
  have size : indexWidth (U n) ≤ space P A n := Nat.le_add_left ..
  rw [startAt,ticks,bootAt,Script.bind_run,ProverInitializationCoins.run _ _ _ size,PMF.bind_map]
  simp only [PMF.map_comp,PMF.map_bind,Function.comp_apply]
  rw [choose,← PermutationDecoder.map_uniform (basis (indexWidth (U n))),PMF.bind_map]
  rfl

/-- The supplied signal occupies classical control only. It contributes
no exchanges to the transcript, including in the zero-session case. -/
theorem past_legal (a : Uniform A) (i : ℕ) (x : Result A n)
    (hx : x ∈ (pastLaw P A n s i).support) :
    x.1.1.length = i * P.rounds n ∧ Legal P A n x.1 := by
  have h := many_reach a n (row A n s.val) i (blankState 0) x (legal P A n s.val) hx
  exact ⟨by simpa [row] using h.1,h.2.1⟩

def window (a : Uniform A) (j : ℕ) (i : Fin (U n)) (x : Result A n) (r : Tape P n)
    (y : Result A n) (hx : x ∈ (pastLaw P A n s i.val).support)
    (hy : y ∈ (current P A n j x r).support) : Cut P A n j := by
  have h := past_legal P A n s a i.val x hx
  have g := rounds_reach a n x.1.1 r x.1.2 j x.2 y h.2.2 hy
  exact ⟨i,(x.1.1,y.1.2),y.1.1,h.1,g.1,⟨h.2.1,g.2.2⟩,g.2.1⟩

end
end OwfCommit.PublicLength
