import V19ResponderProofEmbed

/-! A state relation can change at each clock tick. Classical decoding may forget unobservable recording data. -/
namespace OwfCommit.V19ResponderProofLink

open ClassicalInteraction Matrix V19FiniteGateSet V19FlowProofPlan
open V19ScheduleProofPlan (pad)
open V19CoherentProofPad (slice)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open V19HeavyParentInstrument V19PropagateProof V19ResponderProofLocal

open V19ResponderProofEmbed (route pull_route pull_constant)

variable {X Y α β : Type} {d D k t s : ℕ}

abbrev Relation (d D : ℕ) := Operator d → Operator D → Prop

def Live (before after : Relation d D) (f : X → α)
    (P : Plan (Option α) D k) (t : ℕ) (W : Program (Option X) d) : Prop :=
  ∀ (A : Option X → Operator d) (B : Option α → Operator D), A none = 0 → B none = 0 →
    (∀ x, after (A (some x)) (B (some (f x)))) → before (pull W A) (eval P t [] B)

def Final (before : Relation d D) (P : Plan (Option X) D k) (t : ℕ)
    (W : Program (Option X) d) : Prop :=
  ∀ test : Option X → Bool, test none = false →
    before (pull W (fun x => if test x then 1 else 0))
      (eval P t [] (fun x => if test x then 1 else 0))

variable {R S T : Relation d D} {f : X → α} {g : Y → β}
    {P : Plan (Option α) D k} {W : Program (Option X) d}
    {Q : Option α → Plan (Option β) D k} {V : Option X → Program (Option Y) d}

theorem pure (x : X) : Live R R f (constant (k := k) (some (f x))) t (Program.pure (some x) d) := by
  intro A B _ _ h
  rw [pull_constant,eval_constant]
  exact h x

theorem none_live (h : R 0 0) :
    Live R S f (constant (k := k) none) t (Program.pure none d) := by
  intro A B a b _
  rw [pull_constant,eval_constant,a,b]
  exact h

theorem none_final (h : R 0 0) :
    Final (X := X) R (constant (k := k) none) t (Program.pure none d) := by
  intro test a
  rw [pull_constant,eval_constant,a]
  exact h

theorem Live.bind (a : Live R S f P t W)
    (v : V none = Program.pure none _) (q : Q none = constant none)
    (b : ∀ x, Live S T g (Q (some (f x))) s (V (some x))) :
    Live R T g (V19ResponderProofLocal.bind P t Q) (t+s) (W.continueWith V) := by
  intro A B ha hb h
  rw [pull_continueWith,eval_bind]
  exact a _ _ (by rw [v,pull_constant,ha]) (by rw [q,eval_constant,hb]) (fun x => b x _ _ ha hb h)

theorem Live.read {Q' : Option α → Plan (Option Y) D k} (a : Live R S f P t W)
    (v : V none = Program.pure none _) (q : Q' none = constant none)
    (b : ∀ x, Final S (Q' (some (f x))) s (V (some x))) :
    Final R (V19ResponderProofLocal.bind P t Q') (t+s) (W.continueWith V) := by
  intro test ht
  rw [pull_continueWith,eval_bind]
  exact a _ _ (by simp [v,pull_constant,ht]) (by simp [q,ht]) (fun x => b x test ht)

theorem Live.change (a : Live R S f P t W)
    (z : S 0 0) (v : Option X → Option Y) (q : Option α → Option β)
    (empty : v none = none) (no : q none = none)
    (ok : ∀ x, q (some (f x)) = (v (some x)).map g) :
    Live R S g (V19ResponderProofLocal.map P q) t (route W v) := by
  intro A B ha hb h
  rw [pull_route,eval_map]
  apply a
  · exact (congrArg A empty).trans ha
  · exact (congrArg B no).trans hb
  intro x
  simp only [Function.comp_apply,ok]
  cases v (some x) with
  | none => simpa only [Option.map_none,ha,hb] using z
  | some y => exact h y

theorem Final.map {P' : Plan (Option X) D k} (a : Final R P' t W) (g : X → Y) :
    Final R (V19ResponderProofLocal.map P' (Option.map g)) t (route W (Option.map g)) := by
  intro test ht
  rw [pull_route,eval_map]
  exact a (test ∘ Option.map g) ht

end
end OwfCommit.V19ResponderProofLink

