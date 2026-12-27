import OwfCommit.Recording.ResponseSampler.Link
import OwfCommit.Circuits.RowSynthesis.Rows

/-! A single typed transition describes the ordinary, recording and post-recording cases of every strategy. The retained target is changed only on the chosen row. -/
namespace OwfCommit.RecorderConstructionNode

open ClassicalInteraction InteractiveHashing Matrix
open HeavyParentInstrument (Program)
open CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open ResponseSamplerEmbed (route pull_route pull_constant)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open ResponseSamplerLink (Relation Live)
open MeasuredProgramPlan (Plan Bounded eval)
open EffectBound (pull pull_continueWith)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {Q A : Type} {d D k t w r : ℕ}

abbrev Row (Q : Type) (w : ℕ) := Bits w × Bool × Q × Bits (w+1)
abbrev History (Q : Type) (r w : ℕ) := PublicTranscript r w × Q

def carry (y : Bits (w+1)) (u : Bits w × Bool × Q) : Row Q w := (u.1,u.2.1,u.2.2,y)

def extend (h : Bits (w+r)) (b : Bool) (x : History Q r w) : History Q (r+1) w :=
  (((h,b),x.1),x.2)

def next (s : Fin (r+2)) : Fin (r+1) := ⟨s.val - 1,by omega⟩

def tick (s : Fin (r+2)) := decide (s.val = 1)

abbrev Nodes (Q : Type) (d : ℕ) := ∀ pos w q, Node Q d pos w q

variable (N : Nodes Q d)

def action (pos w : ℕ) (q : Q) (useRecord : Bool) (y : Bits (w+1)) :
    Program (Option (Row Q w)) d :=
  if useRecord then (N pos w q).recordThenRewind
  else route ((N pos w q).rewind y) (Option.map (carry y))

def later (r w pos : ℕ) (s : Fin (r+1)) :
    Option (Row Q (w+r)) → Program (Option (History Q (r+1) w)) d
  | none => Program.pure none _
  | some (h,b,q,z) => route (branch N r w (pos+1) s (Fin.tail z) q) (Option.map (extend h b))

theorem zero (w pos : ℕ) (s : Fin 1) (y : Bits (w+0)) (q : Q) :
    branch N 0 w pos s y q = Program.pure (some ((),q)) d := by
  rw [Subsingleton.elim s 0,branch_zero,normal]

theorem step (r w pos : ℕ) (s : Fin (r+2)) (y : Bits (w+(r+1))) (q : Q)
    (B : Option (History Q (r+1) w) → Operator d) :
    pull (branch N (r+1) w pos s y q) B =
      pull (action N pos (w+r) q (tick s) y)
        (fun o => pull (later N r w pos (next s) o) B) := by
  cases s using Fin.cases with
  | zero =>
    rw [branch_zero,normal,pull_continueWith,show tick (r := r) 0 = false by rfl,
      show next (r := r) 0 = 0 by rfl,action,ite_eq_right (by decide),pull_route]
    apply congrArg (pull _)
    funext o
    cases o <;> rfl
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      rw [branch_succ,switchAt,Fin.cases_zero,pull_continueWith,
        show tick (0 : Fin (r+1)).succ = true by rfl,
        show next (0 : Fin (r+1)).succ = 0 by rfl,action,ite_eq_left rfl]
      apply congrArg (pull _)
      funext o
      cases o <;> rfl
    | succ i =>
      have ht : tick i.succ.succ = false := by simp [tick]
      rw [branch_succ,switchAt,Fin.cases_succ,pull_continueWith,ht,
        show next i.succ.succ = i.succ by rfl,action,ite_eq_right (by decide),pull_route]
      apply congrArg (pull _)
      funext o
      cases o <;> rfl

end

end OwfCommit.RecorderConstructionNode
