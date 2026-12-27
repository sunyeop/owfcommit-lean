import OwfCommit.Circuits.Turing.MathlibTMBase

/-!
# Clock preservation and the length of the inclusive right tape

A transition can increase the distance to the last nonblank symbol on
the right by at most one. The copy phase can therefore be charged to the
initial input and the number of transitions, even when TM0 makes no move.
-/
namespace OwfCommit.UniformTuringMachine

open CircuitTMReverse (Word Symbol TM)
open Turing
open StateTransition (EvalsToInTime)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {Λ : Type} [Inhabited Λ]

def Blank (T : Tape Symbol) (n : ℕ) : Prop :=
  ∀ i : ℕ, n ≤ i → T.nth i = none

theorem initial_blank (w : Word) : Blank (Tape.mk₁ (w.map some)) w.length := by
  intro i h
  rw [initial_tape]
  simp [CircuitTMReverse.load,List.getElem?_eq_none h]

theorem Blank.length {T : Tape Symbol} {n : ℕ} (h : Blank T n)
    {v : Word} (result : T.right₀ = word v) : v.length ≤ n := by
  by_contra! lt
  have atN := h n le_rfl
  rw [← Tape.right₀_nth,result,word_nth,List.getElem?_eq_getElem lt] at atN
  contradiction

theorem Blank.move {T : Tape Symbol} {n : ℕ} (h : Blank T n) (d : Dir) :
    Blank (T.move d) (n+1) := by
  intro i hi
  cases d with
  | left =>
    rw [Tape.move_left_nth,show (i : ℤ) - 1 = ((i-1 : ℕ) : ℤ) by omega]
    exact h _ (by omega)
  | right =>
    rw [Tape.move_right_nth,show (i : ℤ) + 1 = ((i+1 : ℕ) : ℤ) by omega]
    exact h _ (by omega)

theorem Blank.write {T : Tape Symbol} {n : ℕ} (h : Blank T n) (b : Symbol) :
    Blank (T.write b) (n+1) := by
  intro i hi
  rw [Tape.write_nth,ite_eq_right (by omega)]
  exact h _ (by omega)

theorem Blank.step {M : TM0.Machine Symbol Λ} {a z : TM0.Cfg Symbol Λ}
    {n : ℕ} (h : Blank a.Tape n) (go : TM0.step M a = some z) : Blank z.Tape (n+1) := by
  obtain ⟨q,T⟩ := a
  obtain ⟨⟨p,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp go
  cases s with
  | move d => exact h.move d
  | write b => exact h.write b

variable (M : TM0.Machine Symbol Λ)

def advance (s : Option (TM0.Cfg Symbol Λ)) := s.bind (TM0.step M)

theorem stuck (n : ℕ) : (advance M)^[n] none = none :=
  Function.iterate_fixed (show advance M none = none from rfl) n

theorem steps_induction {z : TM0.Cfg Symbol Λ}
    {P : TM0.Cfg Symbol Λ → ℕ → Prop}
    (zero : P z 0)
    (succ : ∀ a b k, TM0.step M a = some b → P b k → P a (k+1))
    {a : TM0.Cfg Symbol Λ} {k : ℕ} (h : (advance M)^[k] (some a) = some z) : P a k := by
  induction k generalizing a with
  | zero =>
    obtain rfl := Option.some.inj h
    exact zero
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    change (advance M)^[k] (TM0.step M a) = some z at h
    cases go : TM0.step M a with
    | none => rw [go,stuck] at h; contradiction
    | some b =>
      rw [go] at h
      exact succ a b k go (ih h)

theorem blank_after {a z : TM0.Cfg Symbol Λ} {k : ℕ}
    (h : (advance M)^[k] (some a) = some z) :
    ∀ n, Blank a.Tape n → Blank z.Tape (n+k) := by
  refine steps_induction M (P := fun b j => ∀ n, Blank b.Tape n → Blank z.Tape (n+j))
    (fun _ H => H) ?_ h
  intro c b j go ih n init
  rw [show n + (j+1) = n+1+j by omega]
  exact ih _ (init.step go)

theorem output_length {w v : Word} {z : TM0.Cfg Symbol Λ} {t : ℕ}
    (h : EvalsToInTime (TM0.step M) (TM0.init (w.map some)) (some z) t)
    (result : z.Tape.right₀ = word v) : v.length ≤ w.length + h.steps :=
  (blank_after M (a := TM0.init (w.map some)) (z := z) (k := h.steps)
    h.evals_in_steps _ (initial_blank w)).length result

/-- A time-bounded TM0 output, stated entirely in the external model. -/
def Runs (w out : Word) (t : ℕ) : Prop :=
  ∃ z : TM0.Cfg Symbol Λ,
    Nonempty (EvalsToInTime (TM0.step M) (TM0.init (w.map some)) (some z) t) ∧
    TM0.step M z = none ∧ z.Tape.right₀ = ListBlank.mk (out.map some)

theorem reaches_iff (a z : TM0.Cfg Symbol Λ) :
    StateTransition.Reaches (TM0.step M) a z ↔ ∃ k, (advance M)^[k] (some a) = some z := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ go ih =>
      obtain ⟨k,eq⟩ := ih
      refine ⟨k+1,?_⟩
      rw [Function.iterate_succ_apply',eq]
      exact go
  · rintro ⟨k,eq⟩
    exact steps_induction M (P := fun a _ => StateTransition.Reaches (TM0.step M) a z)
      .refl (fun _ _ _ go post => post.head go) eq

/-- Forgetting the bound recovers the inclusive right tape of Mathlib's
partial function exactly. -/
theorem runs_iff_eval (w out : Word) :
    (∃ t, Runs M w out t) ↔ word out ∈ TM0.eval M (w.map some) := by
  rw [TM0.eval,Part.mem_map_iff]
  constructor
  · rintro ⟨_,z,⟨h⟩,stop,output⟩
    exact ⟨z,StateTransition.mem_eval.mpr
      ⟨(reaches_iff M _ _).mpr ⟨h.steps,h.evals_in_steps⟩,stop⟩,output⟩
  · rintro ⟨z,h,output⟩
    obtain ⟨reach,stop⟩ := StateTransition.mem_eval.mp h
    obtain ⟨k,eq⟩ := (reaches_iff M _ _).mp reach
    exact ⟨k,z,⟨⟨⟨k,eq⟩,le_rfl⟩⟩,stop,output⟩

theorem Runs.length {M : TM0.Machine Symbol Λ} {w v : Word} {t : ℕ}
    (h : Runs M w v t) : v.length ≤ w.length + t := by
  obtain ⟨_,⟨e⟩,_,result⟩ := h
  exact (output_length M e result).trans (Nat.add_le_add_left e.steps_le_m _)

variable [Fintype Λ]

theorem simulate {a z : TM0.Cfg Symbol Λ} {k : ℕ}
    (h : (advance M)^[k] (some a) = some z) {out : Word} {t : ℕ}
    (tail : (compile M).Executes (running z) ⟨some out,t⟩) :
    (compile M).Executes (running a) ⟨some out,t+k⟩ := by
  refine steps_induction M (P := fun b j => (compile M).Executes (running b) ⟨some out,t+j⟩)
    tail ?_ h
  intro c b j go ih
  exact TM.Executes.next (step M go) ih

/-- Every TM0 instruction takes one step. Emitting the final right word
and stopping takes exactly its length plus one further step. -/
theorem exact_time {w out : Word} {z : TM0.Cfg Symbol Λ} {t : ℕ}
    (h : EvalsToInTime (TM0.step M) (TM0.init (w.map some)) (some z) t)
    (stop : TM0.step M z = none) (result : z.Tape.right₀ = word out) :
    (compile M).halts ((compile M).single w) ⟨some out,h.steps + out.length + 1⟩ := by
  rw [TM.halts,start,show h.steps + out.length + 1 = out.length + 1 + h.steps by omega]
  exact simulate M (k := h.steps) h.evals_in_steps (finish M z out stop result)

theorem halts {w out : Word} {z : TM0.Cfg Symbol Λ} {t : ℕ}
    (h : EvalsToInTime (TM0.step M) (TM0.init (w.map some)) (some z) t)
    (stop : TM0.step M z = none) (result : z.Tape.right₀ = word out) :
    ∃ cost, cost ≤ w.length + 2*t + 1 ∧
      (compile M).halts ((compile M).single w) ⟨some out,cost⟩ := by
  have len := output_length M h result
  have spent := h.steps_le_m
  exact ⟨_,by omega,exact_time M h stop result⟩

theorem Runs.emits {M : TM0.Machine Symbol Λ} {w v : Word} {t : ℕ}
    (h : Runs M w v t) :
    ∃ cost, cost ≤ t + v.length + 1 ∧
      (compile M).halts ((compile M).single w) ⟨some v,cost⟩ := by
  obtain ⟨_,⟨e⟩,stop,result⟩ := h
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add_right e.steps_le_m _),exact_time M e stop result⟩

end OwfCommit.UniformTuringMachine
