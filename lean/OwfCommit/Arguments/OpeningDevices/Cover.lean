import OwfCommit.Recording.Controller.Program

/-! Lift workspace requirements from a bounded collection of cases
to the original public parameters and reserve the sampling registers. -/
namespace OwfCommit.OpeningDevice

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open TargetReductionEnvelope (bound)
open RecorderControllerBudget (Budget)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r : X → ℕ} {u : X → Word} {v : Y → Word}
    {P : Y → ℕ → ℕ → ℕ → Prop}

def cover (f : Y → X) (P : Y → ℕ → ℕ → ℕ → Prop) (x : X) (j g k : ℕ) :=
  ∀ y, f y = x → P y j g k

theorem cover_budget (f : Y → X) (H : Fits r u) (R : Num r u r)
    (A : Access r u (r ∘ f) v f) (Q : Budget (r ∘ f) v P) :
    Budget r u (cover f P) := by
  obtain ⟨l,b,L,B,K⟩ := Q
  obtain ⟨l',L',leL⟩ := bound f H R A.fit L
  obtain ⟨b',B',leB⟩ := bound f H R A.fit B
  refine ⟨l',b',L',B',?_⟩
  intro j g J G hj hg
  obtain ⟨m,M,hm⟩ := K (A.get J) (A.get G)
    (fun y => (leL y).trans (hj _)) (fun y => (leB y).trans (hg _))
  obtain ⟨t,T,ht⟩ := bound f H R A.fit M
  refine ⟨t,T,?_⟩
  rintro x k hk y rfl
  exact hm _ k ((ht y).trans hk)

structure FitsTable (p d N T m j g k : ℕ) : Prop where
  left : 2*(j+2) ≤ k
  right : 2*(g+2) ≤ k
  room : p+j+2+(g+2) ≤ k
  seed : d ≤ k
  stop : N ≤ k
  tape : T*m ≤ k

theorem register_budget {p d N T m : X → ℕ} (H : Fits r u)
    (S : Num r u p) (D : Num r u d) (B : Num r u N) (U : Num r u T) (M : Num r u m) :
    Budget r u (fun x => FitsTable (p x) (d x) (N x) (T x) (m x)) := by
  refine ⟨_,_,number H 0,number H 0,?_⟩
  intro j g J G _ _
  have two := number H 2
  have l := times H two (plus H J two)
  have z := times H two (plus H G two)
  have a := plus H (plus H (plus H S J) two) (plus H G two)
  refine ⟨_,plus H (plus H (plus H l z) a) (plus H (plus H D B) (times H U M)),?_⟩
  intro x k e
  constructor <;> omega

end
end OwfCommit.OpeningDevice
