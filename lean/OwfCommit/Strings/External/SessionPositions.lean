import OwfCommit.Strings.External.SessionCompile

/-!
# The state before a late length draw

A supported prefix records the state before the live session, the
receiver tape and the resulting state together. Its law is independent
of the number of sessions to be appended by the final call.
-/
namespace OwfCommit.LengthSession

open StringCommitment (Sender Uniform Result Tape pastLaw current coins Cut batch initial sessionSteps
  catRow session_run batch_add batch_succ located routed onePosition allPositions
  atStart atStart_expand atStart_mean window step current_next join_congr)
open SharedOpening (blankState)
open ArgumentImplementationPad (extend)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open LengthTail (Length)
open TerminalCircuitPaths (finite)
open NativeSenderOpening (process reply)
open PrefixExecution (Process)
open private OwfCommit.ProverResponseLaw.support_bind_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000
set_option maxRecDepth 2700

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (n : ℕ)

abbrev Sample := Result A n × Tape P n × Result A n

def sample (i : Fin (U n)) : PMF (Sample P A n) :=
  (pastLaw P A n i.val).bind fun x =>
    (coins P n).bind fun r =>
      (current P A n (P.rounds n) x r).map fun y => (x,r,y)

theorem sample_finite (i : Fin (U n)) : (sample P A n i).support.Finite := by
  apply OwfCommit.ProverResponseLaw.support_bind_finite
  · exact finite _ _ [] _
  intro x
  apply OwfCommit.ProverResponseLaw.support_bind_finite
  · exact Set.toFinite _
  intro r
  rw [PMF.support_map]
  exact (finite _ _ [] _).image _

theorem sample_support (i : Fin (U n)) (t : Sample P A n) (ht : t ∈ (sample P A n i).support) :
    t.1 ∈ (pastLaw P A n i.val).support ∧
      t.2.2 ∈ (current P A n (P.rounds n) t.1 t.2.1).support := by
  obtain ⟨x,hx,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨r,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨hx,hy⟩

def remaining (i : Fin (U n)) (l : Length (U n) i.val) (t : Sample P A n) :=
  batch P A n (l.val-(i.val+1)) (catRow A n t.1 t.2.2)

theorem batch_split (i : Fin (U n)) (l : Length (U n) i.val) :
    batch P A n l.val (initial,blankState 0) =
      (sample P A n i).bind (remaining P A n i l) := by
  have eq : batch P A n l.val (initial,blankState 0) =
      batch P A n (i.val+1 + (l.val-(i.val+1))) (initial,blankState 0) :=
    congrArg (fun j => batch P A n j (initial,blankState 0)) (Nat.add_sub_of_le l.property.1).symm
  rw [eq,batch_add,batch_succ,PMF.bind_bind,sample,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [session_run,PMF.bind_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.bind_map,PMF.bind_map]
  rfl

variable (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))

local notation "C₀" => circuit B n ⟨A.width n+k,seed.word⟩
local notation "L₀" => (fun _ : Transcript => true)
local notation "F₀" => process C₀ P n L₀

theorem position_eq (i : StringCommitment.Index U n) (h : i.val < U n) :
    onePosition P A n B k seed (P.rounds n) i =
      (sample P A n ⟨i.val,h⟩).map
        (fun t => located P A n B k seed ⟨i.val,h⟩ t.1 t.2.1 t.2.2) := by
  rw [onePosition,dite_eq_left h,sample,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.map_comp]
  rfl

/-- The proof only uses the first and intermediate calls. In particular
the final score hypothesis is never used in the recursion. -/
theorem positions_run {arm : Arms A} (a : Uniform A) (H : Implements P A arm n B k seed)
    (j : ℕ) (pos : 0 < j) (le : j ≤ P.rounds n) :
    (F₀).run j = allPositions P A n B k seed j := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      rw [Process.run,Process.run]
      change (((coins P n).map (NativeSenderOpening.start C₀ P n)).map some).bind _ = _
      rw [PMF.bind_map,PMF.bind_map]
      have eq (r : Tape P n) :
          (F₀).advance 0 (some (NativeSenderOpening.start C₀ P n r)) =
            (StringCommitment.choose U n).bind (atStart P A n B k seed r) := by
        change (((C₀).send 0 [] []).run (C₀).initial).map _ = _
        rw [H.first]
        exact atStart_expand P A n B k seed r
      simp only [Function.comp_def,eq]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext (atStart_mean P A n B k seed))
    have live := Nat.pos_of_ne_zero hj
    rw [Process.run,ih live (Nat.le_of_succ_le le),allPositions,PMF.bind_bind,allPositions]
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
      let q := window P A n a j ⟨i.val,hi⟩ x r y hx hy
      change (((C₀).send j q.t q.bytes).run (extend (A.width n) k y.2)).map
        (reply C₀ P n L₀ ⟨r,q.t,q.bytes,extend (A.width n) k y.2⟩) = _
      rw [H.send q live le,step,PMF.map_comp,PMF.map_comp]
      rfl
    · rw [onePosition,dite_eq_right hi,onePosition,dite_eq_right hi,PMF.pure_bind]
      rfl

end
end OwfCommit.LengthSession
