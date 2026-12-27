import OwfCommit.Recording.Controller.Guard
import OwfCommit.Hashing.TargetReduction.Envelope
import OwfCommit.Recording.ResponseSampler.Compose

/-! Public-size encodings of the prefix and the three additional
arguments supplied to a local repair. -/
namespace OwfCommit.RecorderControllerRequest

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open RecorderControllerGuard (Short)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History)
open TargetReductionEnvelope (extend)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r L c : X → ℕ} {u : X → Word}

structure Query (L c : X → ℕ) where
  x : X
  t : Short record (L x)
  w : Short id (L x)
  h : Short id (L x)
  i : Fin (c x)

structure Prefix (r : X → ℕ) (u : X → Word) {Y : Type}
    (s : Y → ℕ) (v : Y → Word) (p : Y → Query L c) : Prop where
  base : Access r u s v (fun y => (p y).x)
  history : History s v (fun y => (p y).t.val)
  mask : Computes s v (fun y => (p y).w.val)
  ctrl : Computes s v (fun y => (p y).h.val)
  site : Num s v (fun y => (p y).i.val)

abbrev cost (r : X → ℕ) (y : Query L c) := r y.x

structure Packed (r : X → ℕ) (u : X → Word) (v : Query L c → Word) : Prop where
  code : Prefix r u (cost r) v id
  access : ∀ {Y : Type} {s : Y → ℕ} {w : Y → Word} (p : Y → Query L c),
    Prefix r u s w p → Access (cost r) v s w p

theorem pack (H : Fits r u) (R : Num r u r) (B : Num r u L) (C : Num r u c) :
    ∃ v : Query L c → Word, Packed r u v := by
  let a : Query L c → X := Query.x
  have S := plus H B (number H 1)
  obtain ⟨v₁,h₁,t,A₁,b₁⟩ := extend a (fun y => record y.t.val) H R S (fun y => y.t.property)
  obtain ⟨v₂,h₂,m,A₂,b₂⟩ := extend id (fun y : Query L c => y.w.val) h₁
    (A₁.get R) (A₁.get S) (fun y => y.w.property)
  obtain ⟨v₃,h₃,w,A₃,b₃⟩ := extend id (fun y : Query L c => y.h.val) h₂
    (A₂.get (A₁.get R)) (A₂.get (A₁.get S)) (fun y => y.h.property)
  have A := (A₁.trans A₂).trans A₃
  obtain ⟨v₄,_,i,A₄,b₄⟩ := extend id (digits fun y : Query L c => y.i.val) h₃
    (A.get R) (A.get C) (by intro y; simp only [digits,StackProgramUnary.ones,List.length_replicate]; exact y.i.isLt.le)
  refine ⟨v₄,⟨⟨A.trans A₄,A₄.get (A₃.get (A₂.get t)),A₄.get (A₃.get m),A₄.get w,i⟩,?_⟩⟩
  intro Y s z p Q
  exact b₄ p (b₃ p (b₂ p (b₁ p Q.base Q.history) Q.mask) Q.ctrl) Q.site

end
end OwfCommit.RecorderControllerRequest
