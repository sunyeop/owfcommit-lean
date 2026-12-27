import OwfCommit.Strings.Split

/-! The first round. The real receiver tape is independent of both the
chosen position and the simulated prefix. Padded positions abort. -/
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

abbrev Index (m : ℕ → ℕ) (n : ℕ) := Fin (2^indexWidth (m n))
def choose (m : ℕ → ℕ) (n : ℕ) := PMF.uniformOfFintype (Index m n)

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)
local notation "F₀" => process C₀ P n L₀

def located (i : Fin (m n)) (x : Result A n) (r : Tape P n) (y : Result A n) :
    Option (Position C₀ P n) :=
  some ⟨r,y.1.1,pack i.val (x.1.1,y.1.2),extend (A.width n) k y.2⟩

def routed (j : ℕ) (i : Fin (m n)) (x : Result A n) (r : Tape P n) :=
  (current P A n j x r).map (located P A n B k seed i x r)

def onePosition (j : ℕ) (i : Index m n) : PMF (Option (Position C₀ P n)) :=
  if h : i.val < m n then
    (pastLaw P A n i.val).bind fun x =>
      (coins P n).bind (routed P A n B k seed j ⟨i.val,h⟩ x)
  else PMF.pure none

def allPositions (j : ℕ) :=
  (choose m n).bind (onePosition P A n B k seed j)

def atStart (r : Tape P n) (i : Index m n) :=
  ((simulatePrefixAndSend P A n i.val).run (m n * sessionSteps P n + 1) (blankState 0)).map fun p =>
    reply C₀ P n L₀ (NativeSenderOpening.start C₀ P n r)
      (Option.map (fun (w,c,ρ) => (w,c,extend (A.width n) k ρ)) (read pair p))

theorem atStart_mean (i : Index m n) :
    ((coins P n).bind fun r => atStart P A n B k seed r i) =
      onePosition P A n B k seed 1 i := by
  by_cases hi : i.val < m n
  · simp only [onePosition,atStart,simulatePrefixAndSend,hi,ite_true,Script.bind_run,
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
  · simp only [onePosition,atStart,simulatePrefixAndSend,hi,ite_false,Script.pure_run,PMF.pure_map]
    change ((coins P n).bind (fun _ => PMF.pure (none : Option (Position C₀ P n)))) = _
    simp

theorem atStart_expand (r : Tape P n) :
    (start P A n k).map (reply C₀ P n L₀ (NativeSenderOpening.start C₀ P n r)) =
      (choose m n).bind (atStart P A n B k seed r) := by
  have size : indexWidth (m n) ≤ space P A n := Nat.le_add_left ..
  rw [start,ticks,samplePositionAndSend,Script.bind_run,ProverInitializationCoins.run _ _ _ size,PMF.bind_map]
  simp only [PMF.map_comp,PMF.map_bind,Function.comp_apply]
  rw [choose,← PermutationDecoder.map_uniform (basis (indexWidth (m n))),PMF.bind_map]
  rfl

theorem first_round (H : Implements P A n B k seed) :
    (F₀).run 1 = allPositions P A n B k seed 1 := by
  rw [Process.run,Process.run]
  change (((coins P n).map (NativeSenderOpening.start C₀ P n)).map some).bind _ = _
  rw [PMF.bind_map,PMF.bind_map]
  have eq (r : Tape P n) :
      (F₀).advance 0 (some (NativeSenderOpening.start C₀ P n r)) =
      (choose m n).bind (atStart P A n B k seed r) := by
    change (((C₀).send 0 [] []).run (C₀).initial).map _ = _
    rw [H.first]
    exact atStart_expand P A n B k seed r
  simp only [Function.comp_def,eq]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext (atStart_mean P A n B k seed))

end
end OwfCommit.StringCommitment
