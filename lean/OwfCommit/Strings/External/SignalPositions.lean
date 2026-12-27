import OwfCommit.Strings.External.SignalPositionsBase
import OwfCommit.Strings.External.SignalFirst
import OwfCommit.Strings.External.SignalCompileBase

/-!
# The distribution of positions with a sampled initial word

The receiver tape is independent of both the initial signal and the
position. Their order can be exchanged at the first call. Subsequent
rounds preserve the original signal through the joint prefix law.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Uniform Index Tape coins located routed routed_finite
  step current_next join_congr)
open LengthSession (Arms)
open ArgumentImplementationPad (extend)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open TerminalCircuitPaths (finite)
open NativeSenderOpening (process reply)
open PrefixExecution (Process)
open private OwfCommit.ProverResponseLaw.support_bind_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000
set_option maxRecDepth 2700

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (n : ℕ) (s : Index U n)
    (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)
local notation "F₀" => process C₀ P n L₀

theorem position_eq (i : Index U n) (h : i.val < U n) :
    onePosition P A n s B k seed (P.rounds n) i =
      (sample P A n s ⟨i.val,h⟩).map
        (fun t => located P A n B k seed ⟨i.val,h⟩ t.1 t.2.1 t.2.2) := by
  rw [onePosition,dite_eq_left h,sample,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.map_comp]
  rfl

theorem position_finite (j : ℕ) (i : Index U n) :
    (onePosition P A n s B k seed j i).support.Finite := by
  unfold onePosition
  split
  · exact OwfCommit.ProverResponseLaw.support_bind_finite _ _ (finite _ _ [] _)
      (fun _ => OwfCommit.ProverResponseLaw.support_bind_finite _ _ (Set.toFinite _)
        (fun _ => routed_finite ..))
  · simp [PMF.support_pure]

theorem allPositions_finite (j : ℕ) :
    (allPositions P A n s B k seed j).support.Finite :=
  OwfCommit.ProverResponseLaw.support_bind_finite _ _ (Set.toFinite _)
    (position_finite P A n s B k seed j)

theorem first_round {arm : Arms A} (H : Implements P A arm n B k seed) :
    (F₀).run 1 = (StringCommitment.choose U n).bind fun u => allPositions P A n u B k seed 1 := by
  rw [Process.run,Process.run]
  change (((coins P n).map (NativeSenderOpening.start C₀ P n)).map some).bind _ = _
  rw [PMF.bind_map,PMF.bind_map]
  have eq (r : Tape P n) :
      (F₀).advance 0 (some (NativeSenderOpening.start C₀ P n r)) =
        (StringCommitment.choose U n).bind fun u =>
          (StringCommitment.choose U n).bind (atStart P A n u B k seed r) := by
    change (((C₀).send 0 [] []).run (C₀).initial).map _ = _
    rw [H.first,PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun u => atStart_expand P A n u B k seed r)
  simp only [Function.comp_def,eq]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext u
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext (atStart_mean P A n u B k seed))

theorem positions_next {arm : Arms A} (a : Uniform A) (H : Implements P A arm n B k seed)
    (j : ℕ) (pos : 0 < j) (lt : j < P.rounds n) :
    (allPositions P A n s B k seed j).bind ((F₀).advance j) =
      allPositions P A n s B k seed (j+1) := by
  rw [allPositions,PMF.bind_bind,allPositions]
  apply congrArg (PMF.bind _)
  funext i
  by_cases hi : i.val < U n
  · rw [onePosition,dite_eq_left hi,onePosition,dite_eq_left hi,PMF.bind_bind]
    apply join_congr
    intro x hx
    rw [PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext r
    rw [routed,PMF.bind_map,routed,current_next,PMF.map_bind]
    apply join_congr
    intro y hy
    let q := window P A n s a j ⟨i.val,hi⟩ x r y hx hy
    change (((C₀).send j q.t q.bytes).run (extend (A.width n) k y.2)).map
      (reply C₀ P n L₀ ⟨r,q.t,q.bytes,extend (A.width n) k y.2⟩) = _
    rw [H.send q pos lt,step,PMF.map_comp,PMF.map_comp]
    rfl
  · rw [onePosition,dite_eq_right hi,onePosition,dite_eq_right hi,PMF.pure_bind]
    rfl

/-- The initial word is sampled only once for the whole prefix. -/
theorem positions_run {arm : Arms A} (a : Uniform A) (H : Implements P A arm n B k seed)
    (j : ℕ) (pos : 0 < j) (le : j ≤ P.rounds n) :
    (F₀).run j = (StringCommitment.choose U n).bind fun u => allPositions P A n u B k seed j := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      exact first_round P A n B k seed H
    have live := Nat.pos_of_ne_zero hj
    rw [Process.run,ih live (Nat.le_of_succ_le le),PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun u => positions_next P A n u B k seed a H j live le)

end
end OwfCommit.PublicLength
