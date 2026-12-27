import OwfCommit.Recording.Controller.Request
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


open RepairOperation (label)
variable {e z b : X → ℕ} {v : Query L c → Word}

structure Fresh (L c e : X → ℕ) where
  q : Query L c
  y : Option (Fin (e q.x))

structure Slot (L c e z b : X → ℕ) where
  q : Query L c
  y : Fin (e q.x)
  index : Fin (z q.x)
  tape : Bits (b q.x)

abbrev fuel (r : X → ℕ) (y : Fresh L c e) := r y.q.x
abbrev ticks (r : X → ℕ) (y : Slot L c e z b) := r y.q.x

structure RootInput (r : X → ℕ) (u : X → Word) (w : Fresh L c e → Word) : Prop where
  branch : Prefix r u (fuel r) w Fresh.q
  value : Computes (fuel r) w (fun y => label y.y)
  access : ∀ {Y : Type} {s : Y → ℕ} {a : Y → Word} (p : Y → Fresh L c e),
    Prefix r u s a (fun y => (p y).q) → Computes s a (fun y => label (p y).y) →
    Access (fuel r) w s a p

structure LocalInput (r : X → ℕ) (u : X → Word) (w : Slot L c e z b → Word) : Prop where
  branch : Prefix r u (ticks r) w Slot.q
  value : Num (ticks r) w (fun y => y.y.val)
  site : Num (ticks r) w (fun y => y.index.val)
  tape : Computes (ticks r) w (fun y => List.ofFn y.tape)
  access : ∀ {Y : Type} {s : Y → ℕ} {a : Y → Word} (p : Y → Slot L c e z b),
    Prefix r u s a (fun y => (p y).q) → Num s a (fun y => (p y).y.val) →
    Num s a (fun y => (p y).index.val) → Computes s a (fun y => List.ofFn (p y).tape) →
    Access (ticks r) w s a p

theorem Prefix.pull {Y Z : Type} {s : Y → ℕ} {w : Y → Word} {p : Y → Query L c}
    {q : Z → Y} {a : Z → ℕ} {v : Z → Word}
    (P : Prefix r u s w p) (A : Access s w a v q) :
    Prefix r u a v (fun y => p (q y)) :=
  ⟨P.base.trans A,A.get P.history,A.get P.mask,A.get P.ctrl,A.get P.site⟩

variable (R : Num r u r) (E : Num r u e) (P : Packed r u v)

include R E P in
theorem fresh : ∃ w : Fresh L c e → Word, RootInput r u w := by
  have A := P.code.base
  have cap := plus A.fit (A.get E) (number A.fit 1)
  obtain ⟨w,_,read,D,rebase⟩ := extend (Fresh.q (L:=L) (c:=c) (e:=e))
    (fun y => label y.y) A.fit (A.get R) cap (by
      intro y
      change (label y.y).length ≤ e y.q.x + 1
      cases y.y with
      | none => exact Nat.le_add_left 1 _
      | some i =>
        simp only [label,ResponseSamplerOption.encode,List.length_cons,digits,
          StackProgramUnary.ones,List.length_replicate]
        exact Nat.succ_le_succ i.isLt.le)
  exact ⟨w,P.code.pull D,read,fun p B V => rebase p (P.access _ B) V⟩

include R E P in
theorem slot (Z : Num r u z) (B : Num r u b) :
    ∃ w : Slot L c e z b → Word, LocalInput r u w := by
  have A := P.code.base
  let f : Slot L c e z b → Query L c := Slot.q
  obtain ⟨v₁,h₁,N,A₁,b₁⟩ := extend f (digits fun y => y.y.val)
    A.fit (A.get R) (A.get E) (by
      intro y
      simp only [digits,StackProgramUnary.ones,List.length_replicate]; exact y.y.isLt.le)
  have A' := A.trans A₁
  obtain ⟨v₂,h₂,M,A₂,b₂⟩ := extend id (digits fun y : Slot L c e z b => y.index.val)
    h₁ (A'.get R) (A'.get Z) (by
      intro y
      simp only [digits,StackProgramUnary.ones,List.length_replicate]; exact y.index.isLt.le)
  have A'' := A'.trans A₂
  obtain ⟨v₃,_,W,A₃,b₃⟩ := extend id (fun y : Slot L c e z b => List.ofFn y.tape)
    h₂ (A''.get R) (A''.get B) (by intro y; rw [List.length_ofFn]; exact le_rfl)
  refine ⟨v₃,⟨P.code.pull ((A₁.trans A₂).trans A₃),A₃.get (A₂.get N),A₃.get M,W,?_⟩⟩
  intro Y s a p T U V W'
  exact b₃ p (b₂ p (b₁ p (P.access _ T) U) V) W'

end
end OwfCommit.RecorderControllerRequest
