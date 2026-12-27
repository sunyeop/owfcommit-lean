import OwfCommit.Recording.Controller.PairUniform
import OwfCommit.Arguments.OpeningDevices.Cost
import OwfCommit.Hashing.TargetReduction.Envelope

/-! A lower bound for each of the two tag lengths, followed by a lower
bound for the common clock after those lengths have been chosen. -/
namespace OwfCommit.RecorderControllerBudget

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open TargetReductionEnvelope (bound)
open AdaptiveTrial (Device Built)
open TrialWireCompare (cost)
open RecorderControllerKit (Kit pair Uniform uniform)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r : X → ℕ} {u : X → Word}
  {P Q : X → ℕ → ℕ → ℕ → Prop}

def Budget (r : X → ℕ) (u : X → Word) (P : X → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ a b, Num r u a ∧ Num r u b ∧
    ∀ {j g}, Num r u j → Num r u g → (∀ x, a x ≤ j x) → (∀ x, b x ≤ g x) →
      ∃ h, Num r u h ∧ ∀ x k, h x ≤ k → P x (j x) (g x) k

theorem Budget.join (A : Budget r u P) (B : Budget r u Q) (H : Fits r u) :
    Budget r u (fun x j g k => P x j g k ∧ Q x j g k) := by
  obtain ⟨a,b,U,V,K⟩ := A
  obtain ⟨c,d,T,W,L⟩ := B
  refine ⟨_,_,plus H U T,plus H V W,?_⟩
  intro j g J G left right
  obtain ⟨m,M,F⟩ := K J G (fun x => (Nat.le_add_right _ _).trans (left x))
    (fun x => (Nat.le_add_right _ _).trans (right x))
  obtain ⟨n,N,R⟩ := L J G (fun x => (Nat.le_add_left _ _).trans (left x))
    (fun x => (Nat.le_add_left _ _).trans (right x))
  exact ⟨_,plus H M N,fun x k h =>
    ⟨F x k ((Nat.le_add_right _ _).trans h),R x k ((Nat.le_add_left _ _).trans h)⟩⟩

variable {p n : Y → ℕ} {v : Y → Word}
  {D : ∀ i, Device (p i) (n i)} {E : ∀ i, Device (p i) 1}

structure Enough {p n : ℕ} (D : Device p n) (E : Device p 1) (j g k : ℕ) : Prop where
  left : D.j ≤ j
  right : E.j ≤ g
  trial : 128*D.word.length + (2*j+(j+1)^3) ≤ k
  estimate : 128*E.word.length + (2*g+(g+1)^3) ≤ k
  compare : cost (n+1) ≤ k

def limit (f : Y → X) (D : ∀ i, Device (p i) (n i)) (E : ∀ i, Device (p i) 1)
    (x : X) (j g k : ℕ) : Prop :=
  ∀ y, f y = x → Enough (D y) (E y) j g k

theorem budget (f : Y → X) (H : Fits r u) (R : Num r u r)
    (A : Access r u (r ∘ f) v f) (M : Num (r ∘ f) v p) (N : Num (r ∘ f) v n)
    (L : Built (r ∘ f) v D) (B : Built (r ∘ f) v E) :
    Budget r u (limit f D E) := by
  obtain ⟨a,U,left⟩ := bound f H R A.fit L.width
  obtain ⟨b,V,right⟩ := bound f H R A.fit B.width
  refine ⟨a,b,U,V,?_⟩
  intro j g J G hj hg
  obtain ⟨m,T,t⟩ := TrialSubspaceKit.cost A.fit M N (A.get J) L
  obtain ⟨s,W,w⟩ := TrialSubspaceKit.cost A.fit M (number A.fit 1) (A.get G) B
  obtain ⟨h,F,le⟩ := bound f H R A.fit (plus A.fit T W)
  refine ⟨h,F,?_⟩
  rintro x k hk y rfl
  have hm : m y ≤ k := (Nat.le_add_right _ _).trans ((le y).trans hk)
  have hs : s y ≤ k := (Nat.le_add_left _ _).trans ((le y).trans hk)
  exact ⟨(left y).trans (hj _),(right y).trans (hg _),(t y).1.trans hm,
    (w y).1.trans hs,(t y).2.trans hm⟩

variable {j g k : Y → ℕ} (h : ∀ y, Enough (D y) (E y) (j y) (g y) (k y))
    (l : ∀ y, 2*(j y+2) ≤ k y) (a : ∀ y, 2*(g y+2) ≤ k y)

def kit (y : Y) : Kit (p y) (j y) (g y) (n y) (k y) :=
  pair (D y) (E y) (h y).left (h y).right (h y).trial (h y).estimate
    (l y) (a y) (h y).compare

theorem emit {s : Y → ℕ} (M : Num s v p) (J : Num s v j) (G : Num s v g)
    (K : Num s v k) (N : Num s v n) (L : Built s v D) (B : Built s v E) :
    Uniform s v (kit h l a) :=
  uniform (fun y => (h y).left) (fun y => (h y).right)
    (fun y => (h y).trial) (fun y => (h y).estimate) l a
    (fun y => (h y).compare) M J G K N L B

end
end OwfCommit.RecorderControllerBudget
