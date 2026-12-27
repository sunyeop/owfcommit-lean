import OwfCommit.Machines.TapeSimulation.Frames

/-! Simulation of a successful unwrapped run with linear overhead.
Only the output of the original transducer is emitted. -/
namespace OwfCommit.TapeSimulationRun

open UniformWordMachine TapeSimulationProgram TapeSimulationFrames
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {Q : Program}

def Produces (c : Config Q) (t : ℕ) (word : List Bool) : Prop :=
  ∃ r, Q.eval t c = some r ∧ r.output = word

theorem silent {a b : Config Q} {t : ℕ} {out : List Bool}
    (step : Q.step a = .advance b none) (h : Produces b t out) :
    Produces a (t+1) out := by
  obtain ⟨r,hr,eq⟩ := h
  refine ⟨Result.prepend none r,?_,eq⟩
  rw [Program.eval,step]
  simp only [hr,Option.map_some]

variable (P : Program) {t : ℕ} {out : List Bool}

theorem fold_in (u v : List Bool)
    (h : Produces (frame P 3 [] (u.reverse ++ v)) t out) :
    Produces (frame P 0 u v) (t + 2*u.length+1) out := by
  induction u generalizing v with
  | nil =>
    simpa using silent (forward_end P v) (by simpa using h : Produces (frame P 3 [] v) t out)
  | cons b u ih =>
    have k := ih (b::v) (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h)
    rw [List.length_cons,show t+2*(u.length+1)+1 = t+2*u.length+1+1+1 by omega]
    exact silent (forward P b u v) (silent (store P b u v) k)

theorem scan (m : ℕ) (v : List Bool) (h : Produces (frame P 4 [] v) t out) :
    Produces (frame P 3 [] (List.replicate m false ++ true::v)) (t+m+1) out := by
  induction m with
  | zero => exact silent (mark P v) h
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,show t+m.succ+1 = t+m+1+1 by omega]
    exact silent (trim P _) ih

theorem fold_out (u v : List Bool)
    (h : Produces (copied P (P.start (v.reverse ++ u))) t out) :
    Produces (frame P 4 u v) (t + 2*v.length+1) out := by
  induction v generalizing u with
  | nil =>
    simpa using silent (transfer P u) (by simpa using h : Produces (copied P (P.start u)) t out)
  | cons b v ih =>
    have k := ih (b::u) (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h)
    rw [List.length_cons,show t+2*(v.length+1)+1 = t+2*v.length+1+1+1 by omega]
    exact silent (backward P b u v) (silent (recover P b u v) k)

def marked (u : List Bool) (m : ℕ) := u ++ true::List.replicate m false

theorem run (u : List Bool) (m : ℕ) {r : Result} (old : P.run t u = some r)
    {fuel : ℕ} (fits : t + 4*(marked u m).length + 3 ≤ fuel) :
    ∃ s, (wrap P).run fuel (marked u m) = some s ∧ s.output = r.output := by
  have e : Produces (copied P (P.start u)) t r.output := ⟨r,(copy_eval _ _ _).trans old,rfl⟩
  have h := fold_out P [] u.reverse (by simp only [List.reverse_reverse,List.append_nil]; exact e)
  have k := scan P m u.reverse h
  have b := fold_in P (marked u m) [] (t := t+2*u.reverse.length+1+m+1) (out := r.output) (by
    simpa [marked,List.reverse_append,List.append_assoc] using k)
  rw [← start] at b
  obtain ⟨s,hs,eq⟩ := b
  refine ⟨s,(wrap P).run_more_fuel hs ?_,eq⟩
  simp only [marked,List.length_append,List.length_cons,List.length_replicate,List.length_reverse] at *
  omega

end OwfCommit.TapeSimulationRun
