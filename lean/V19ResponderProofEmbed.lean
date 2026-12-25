import V19ResponderProofLocal
import V19PropagateProofLaws

/-! Composition through the same encoded private register. Terminal observables may ignore the final state. -/
namespace OwfCommit.V19ResponderProofEmbed

open ClassicalInteraction Matrix V19FiniteGateSet V19FlowProofPlan
open V19ScheduleProofPlan (pad)
open V19CoherentProofPad (slice)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open V19HeavyParentInstrument V19PropagateProof V19ResponderProofLocal

open private OwfCommit.InstrumentComposition.amplitude from InstrumentComposition

variable {α β : Type} {d D k t s : ℕ}

def route (W : Program α d) (f : α → β) : Program β d :=
  { W with report := f ∘ W.report }

theorem pull_route (W : Program α d) (f : α → β) (E : β → Operator d) :
    pull (route W f) E = pull W (E ∘ f) := rfl

theorem pull_constant (a : α) (E : α → Operator d) :
    pull (Program.pure a d) E = E a := by
  change (∑ _ : Unit, ∑ _ : Fin 1,
    let K := OwfCommit.InstrumentComposition.amplitude ((PMF.pure () : PMF Unit) ()).toReal •
      (1 : Operator d)
    Kᴴ * E a * K) = _
  simp [OwfCommit.InstrumentComposition.amplitude]

def Realizes (e : Fin d ↪ Fin D) (P : Plan α D k) (t : ℕ) (W : Program α d) : Prop :=
  ∀ E : α → Operator D, (eval P t [] E).submatrix e e =
    pull W (fun x => (E x).submatrix e e)

def Reads (e : Fin d ↪ Fin D) (P : Plan α D k) (t : ℕ) (W : Program α d) : Prop :=
  ∀ test : α → Bool, (eval P t [] (fun x => if test x then 1 else 0)).submatrix e e =
    pull W (fun x => if test x then 1 else 0)

variable {e : Fin d ↪ Fin D} {P : Plan α D k} {W : Program α d}
    {Q : α → Plan β D k} {V : α → Program β d}

theorem Realizes.reads (h : Realizes e P t W) : Reads e P t W := by
  intro test
  rw [h _]
  apply congrArg (pull W)
  funext x
  cases test x
  · rfl
  · change (1 : Operator D).submatrix e e = 1
    ext i j : 1
    simp [Matrix.one_apply,e.injective.eq_iff]

theorem realizes_constant (a : α) : Realizes e (constant (k := k) a) t (Program.pure a d) := by
  intro E
  rw [eval_constant,pull_constant]

theorem Realizes.map (h : Realizes e P t W) (f : α → β) :
    Realizes e (V19ResponderProofLocal.map P f) t (route W f) := by
  intro E
  rw [eval_map,h _]
  rfl

theorem Reads.map (h : Reads e P t W) (f : α → β) :
    Reads e (V19ResponderProofLocal.map P f) t (route W f) := by
  intro test
  rw [eval_map]
  exact h (test ∘ f)

theorem Realizes.bind (h : Realizes e P t W) (b : ∀ x, Realizes e (Q x) s (V x)) :
    Realizes e (V19ResponderProofLocal.bind P t Q) (t+s) (W.continueWith V) := by
  intro E
  rw [eval_bind,h _,pull_continueWith]
  exact congrArg (pull W) (funext fun x => b x E)

theorem Realizes.read (h : Realizes e P t W) (b : ∀ x, Reads e (Q x) s (V x)) :
    Reads e (V19ResponderProofLocal.bind P t Q) (t+s) (W.continueWith V) := by
  intro test
  rw [eval_bind,h _,pull_continueWith]
  exact congrArg (pull W) (funext fun x => b x test)

end
end OwfCommit.V19ResponderProofEmbed

