import OwfCommit.Circuits.MeasuredPrograms.Plan

/-! Sequential composition of adaptive measured words uses disjoint segments of one history. -/
namespace OwfCommit.ResponseSamplerLocal

open ClassicalInteraction Matrix FiniteGateSet MeasuredProgramPlan
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β : Type} {d k : ℕ} (P : Plan α d k)

def constant (a : α) : Plan α d k := ⟨fun _ => none,fun _ => a⟩

def map (f : α → β) : Plan β d k := ⟨P.word,fun h => f (P.output h)⟩

def bind (t : ℕ) (Q : α → Plan β d k) : Plan β d k where
  word h :=
    if h.length < t then P.word h else (Q (P.output (h.take t))).word (h.drop t)
  output h := (Q (P.output (h.take t))).output (h.drop t)

@[simp] theorem eval_constant (a : α) (t : ℕ) (h : List (Bits k)) (E : α → Operator d) :
    eval (constant a) t h E = E a := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => rw [eval]; exact ih _

@[simp] theorem eval_map (f : α → β) (t : ℕ) (h : List (Bits k)) (E : β → Operator d) :
    eval (map P f) t h E = eval P t h (E ∘ f) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    have eq : (map P f).word h = P.word h := rfl
    rw [eval,eval,eq]
    cases P.word h <;> simp only [ih]

variable (t : ℕ) (Q : α → Plan β d k)

private theorem suffix (h : List (Bits k)) (ht : h.length = t) (s : ℕ)
    (g : List (Bits k)) (E : β → Operator d) :
    eval (bind P t Q) s (h ++ g) E = eval (Q (P.output h)) s g E := by
  induction s generalizing g with
  | zero =>
    rw [eval,eval]
    simp only [bind,List.take_left' ht,List.drop_left' ht]
  | succ s ih =>
    have later : ¬ (h ++ g).length < t := by simp [ht]
    have choose : (bind P t Q).word (h ++ g) = (Q (P.output h)).word g := by
      simp only [bind,ite_eq_right later,List.take_left' ht,List.drop_left' ht]
    rw [eval,eval,choose]
    cases (Q (P.output h)).word g <;> simp only [List.append_assoc,ih]

private theorem segment (s i : ℕ) (h : List (Bits k)) (ht : h.length + i = t)
    (E : β → Operator d) :
    eval (bind P t Q) (i+s) h E = eval P i h (fun a => eval (Q a) s [] E) := by
  induction i generalizing h with
  | zero => simpa [eval] using suffix P t Q h (by omega) s [] E
  | succ i ih =>
    have choose : (bind P t Q).word h = P.word h := by
      simp only [bind,ite_eq_left (by omega : h.length < t)]
    have step (v : Bits k) := ih (h ++ [v]) (by simp; omega)
    rw [Nat.succ_add,eval,eval,choose]
    cases P.word h <;> simp only [step]

theorem eval_bind (s : ℕ) (E : β → Operator d) :
    eval (bind P t Q) (t+s) [] E = eval P t [] (fun a => eval (Q a) s [] E) :=
  segment P t Q s t [] (by simp) E

theorem bounded_constant (a : α) : Bounded (constant (d := d) (k := k) a) t := by
  intro h _ W eq
  exact nomatch eq

theorem bounded_map (f : α → β) (h : Bounded P t) : Bounded (map P f) t := h

theorem bounded_bind_of_output {s : ℕ} (h : Bounded P t)
    (b : ∀ a : List (Bits k), a.length = t → Bounded (Q (P.output a)) s) :
    Bounded (bind P t Q) (t+s) := by
  intro a ha W hw
  by_cases H : a.length < t
  · exact h a H W (by simpa only [bind,ite_eq_left H] using hw)
  · have le := Nat.le_of_not_lt H
    apply b (a.take t) (by simp [le]) (a.drop t) (by simp; omega) W
    simpa only [bind,ite_eq_right H] using hw

theorem bounded_bind {s : ℕ} (h : Bounded P t) (b : ∀ x, Bounded (Q x) s) :
    Bounded (bind P t Q) (t+s) :=
  bounded_bind_of_output P t Q h (fun _ _ => b _)

end
end OwfCommit.ResponseSamplerLocal
