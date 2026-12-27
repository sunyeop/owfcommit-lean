import OwfCommit.Arguments.Initialization.Script

/-! Counted repetition, retaining the classical result of each completed
iteration. The stride is independent of messages and observed outcomes. -/
namespace OwfCommit.ProverInitializationScript

open ClassicalInteraction ProverInstruments FiniteGateSet
open RoundSchedulePlan (Plan pad pad_read bytes)
open HeavyParentInstrument (Program)
open PreKeyInstrument (measured)
open SharedOpening (Word)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2300
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {X Y Z : Type}

namespace Script

variable (m : ℕ) (f : ℕ → X → Script d k X) (z : X)

def part (m : ℕ) (h : History k) (i : ℕ) := (h.drop (i*m)).take m

def replay (h : History k) : ℕ → X
  | 0 => z
  | i+1 => (f i (replay h i)).value (part m h i)

def loop (a : ℕ) : Script d k X where
  word h := if h.length < a*m then
    (f (h.length / m) (replay m f z h (h.length / m))).word (h.drop ((h.length/m)*m))
    else none
  value h := replay m f z h a


theorem replay_take (h : History k) {i t : ℕ} (le : i*m ≤ t) :
    replay m f z (h.take t) i = replay m f z h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_mul] at le
    rw [replay,replay,ih (by omega)]
    simp only [part,List.drop_take,List.take_take,min_eq_left (show m ≤ t-i*m by omega)]

theorem loop_step (a : ℕ) :
    loop m f z (a+1) = (((loop m f z a).bind (a*m) (f a)).limit ((a+1)*m)) := by
  unfold loop limit bind
  congr 1
  · funext h
    dsimp only
    split
    · rename_i lt
      by_cases fst : h.length < a*m
      · rw [ite_eq_left fst,ite_eq_left fst]
      · have pos : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at lt
        have div : h.length / m = a := by
          apply Nat.div_eq_of_lt_le
          · exact Nat.le_of_not_lt fst
          · exact lt
        rw [ite_eq_right fst,div,replay_take m f z h le_rfl]
    · rfl
  · funext h
    simp only [replay,part,List.take_take,
      min_eq_left (Nat.le_add_right (a*m) m),
      replay_take m f z h le_rfl,List.drop_take,Nat.succ_mul,Nat.add_sub_cancel_left]

theorem loop_run_zero (ρ : State d) :
    (loop m f z 0).run (0*m) ρ = PMF.pure (z,ρ) := by
  rw [Nat.zero_mul]
  rfl

theorem loop_run_succ (a : ℕ) (ρ : State d) :
    (loop m f z (a+1)).run ((a+1)*m) ρ =
      ((loop m f z a).run (a*m) ρ).bind fun p => (f a p.1).run m p.2 := by
  rw [loop_step,limit_run _ le_rfl,Nat.succ_mul,bind_run]

theorem loop_run_first (a : ℕ) (ρ : State d) :
    (loop m f z (a+1)).run ((a+1)*m) ρ =
      ((f 0 z).run m ρ).bind fun p =>
        (loop m (fun i => f (i+1)) p.1 a).run (a*m) p.2 := by
  induction a with
  | zero =>
    rw [loop_run_succ,loop_run_zero,PMF.pure_bind]
    simp only [loop_run_zero]
    exact (PMF.bind_pure _).symm
  | succ a ih =>
    rw [loop_run_succ,ih,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext p
    exact (loop_run_succ ..).symm

def step (f : ℕ → X → Script d k (Option X)) (i : ℕ) (x : Option X) :=
  x.elim (pure none) (f i)

theorem loop_run_none (f : ℕ → X → Script d k (Option X)) (a : ℕ) (ρ : State d) :
    (loop m (step f) none a).run (a*m) ρ = PMF.pure (none,ρ) := by
  induction a with
  | zero => exact loop_run_zero ..
  | succ a ih =>
    rw [loop_run_succ,ih,PMF.pure_bind]
    exact pure_run _ _ _

theorem valid_loop (a : ℕ) (ok : ∀ i, i < a → ∀ x, (f i x).Valid) : (loop m f z a).Valid := by
  induction a with
  | zero =>
    intro h W eq
    simp [loop] at eq
  | succ a ih =>
    rw [loop_step]
    exact ((ih fun i lt => ok i (Nat.lt_succ_of_lt lt)).bind _ (ok a (Nat.lt_succ_self _))).limit _

/-- Abort is absorbing, while the live case passes the reported value forward. -/
def live (A : Script d k (Option X)) (t : ℕ) (B : X → Script d k (Option Y)) :
    Script d k (Option Y) :=
  A.bind t fun o => o.elim (pure none) B

theorem live_run (A : Script d k (Option X)) (t : ℕ) (B : X → Script d k (Option Y))
    (s : ℕ) (ρ : State d) :
    (A.live t B).run (t+s) ρ =
      (A.run t ρ).bind fun p => p.1.elim (PMF.pure (none,p.2)) fun x => (B x).run s p.2 := by
  rw [live,bind_run]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => exact pure_run _ _ _
  | some x => rfl

theorem Valid.live {A : Script d k (Option X)} (ok : A.Valid) (t : ℕ)
    {B : X → Script d k (Option Y)} (next : ∀ x, (B x).Valid) : (A.live t B).Valid :=
  ok.bind t fun o => by cases o; exact valid_pure _; exact next _

end Script
end
end OwfCommit.ProverInitializationScript
