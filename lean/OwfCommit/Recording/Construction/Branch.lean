import OwfCommit.Recording.Construction.Node

/-! Compile every fixed strategy using one timed row operation. Intermediate reports and the measured state pass to the same suffix. -/
namespace OwfCommit.RecorderConstructionBranch

open ClassicalInteraction InteractiveHashing Matrix
open HeavyParentInstrument (Program)
open CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open ResponseSamplerEmbed (route pull_route pull_constant)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open ResponseSamplerLink (Relation Live)
open MeasuredProgramPlan (Plan Bounded eval)
open EffectBound (pull pull_continueWith)
open scoped Classical
open RecorderConstructionNode
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} {d D k t : ℕ}

abbrev Body (Q : Type) (D k : ℕ) :=
  ∀ (_pos w : ℕ), Q → Bool → Bits (w+1) → Plan (Option (Row Q w)) D k

variable (P : Body Q D k) (t : ℕ)

def run : (r w pos : ℕ) → Fin (r+1) → Bits (w+r) → Q → Plan (Option (History Q r w)) D k
  | 0,_,_,_,_,q => constant (some ((),q))
  | r+1,w,pos,s,y,q => bind (P pos (w+r) q (tick s) y) t fun
      | none => constant none
      | some (h,b,u,z) => ResponseSamplerLocal.map
          (run r w (pos+1) (next s) (Fin.tail z) u) (Option.map (extend h b))

variable (N : Nodes Q d) (R : Relation d D)

def Implements (rounds endWidth : ℕ) : Prop :=
  ∀ pos w, pos < rounds → pos + w + 1 = endWidth →
    ∀ q b y, Live R R id (P pos w q b y) t (action N pos w q b y)

def Sized (rounds endWidth : ℕ) : Prop :=
  ∀ pos w, pos < rounds → pos + w + 1 = endWidth → ∀ q b y, Bounded (P pos w q b y) t

variable {P t N R} {rounds endWidth : ℕ}

theorem Implements.live (use : Implements P t N R rounds endWidth)
    (r w pos : ℕ) (time : pos+r ≤ rounds) (width : pos+(w+r) = endWidth)
    (s : Fin (r+1)) (y : Bits (w+r)) (q : Q) :
    Live R R id (run P t r w pos s y q) (r*t) (branch N r w pos s y q) := by
  induction r generalizing pos q with
  | zero =>
    rw [run,RecorderConstructionNode.zero]
    exact ResponseSamplerLink.pure (f := id) ((),q)
  | succ r ih =>
    intro A B a b rel
    rw [step,run,Nat.succ_mul,Nat.add_comm (r*t),eval_bind]
    apply use pos (w+r) (by omega) (by omega) q (tick s) y
    · rw [later,pull_constant,a]
    · exact (eval_constant _ _ _ _).trans b
    · rintro ⟨h,x,u,z⟩
      simp only [id_eq,later,pull_route,eval_map]
      exact ih (pos+1) (by omega) (by omega) (next s) (Fin.tail z) u
        _ _ a b (fun x => rel (extend h _ x))

theorem Sized.bounded (use : Sized P t rounds endWidth)
    (r w pos : ℕ) (time : pos+r ≤ rounds) (width : pos+(w+r) = endWidth)
    (s : Fin (r+1)) (y : Bits (w+r)) (q : Q) :
    Bounded (run P t r w pos s y q) (r*t) := by
  induction r generalizing pos q with
  | zero => rw [run]; exact bounded_constant _ _
  | succ r ih =>
    rw [run,Nat.succ_mul,Nat.add_comm (r*t)]
    apply bounded_bind _ _ _ (use pos (w+r) (by omega) (by omega) q (tick s) y)
    rintro (_|⟨h,x,u,z⟩)
    · exact bounded_constant _ _
    · exact ih (pos+1) (by omega) (by omega) (next s) (Fin.tail z) u

end

end OwfCommit.RecorderConstructionBranch
