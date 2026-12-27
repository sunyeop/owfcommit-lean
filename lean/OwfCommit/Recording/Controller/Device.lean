import OwfCommit.Recording.Controller.Budget
import OwfCommit.Recording.EstimatorCircuit.Cost
import OwfCommit.Recording.EstimatorCircuit.Uniform

/-! The padded estimate needs extra working wires selected before its
execution clock. Both choices can be made on the outer public domain. -/
namespace OwfCommit.RecorderControllerBudget

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open TargetReductionEnvelope (polynomial)
open GuessCircuitCompile (Device Emits)
open EstimatorCircuit (bits_poly budget_poly)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {r : X → ℕ} {u : X → Word}
  {p : Y → ℕ} {v : Y → Word} {D : ∀ i, Device (2^p i)}

structure Space {p : ℕ} (D : Device (2^p)) (j g k : ℕ) : Prop where
  ok : D.word.bits + 4 ≤ j+2+(g+2)
  time : EstimatorCircuit.budget D (j+2+(g+2)) ≤ k

def room (f : Y → X) (D : ∀ i, Device (2^p i)) (x : X) (j g k : ℕ) : Prop :=
  ∀ i, f i = x → Space (D i) j g k

theorem device (f : Y → X) (H : Fits r u) (R : Num r u r)
    (A : Access r u (r ∘ f) v f) (M : Num (r ∘ f) v p)
    (E : Emits (r ∘ f) v D) : Budget r u (room f D) := by
  obtain ⟨a,U,fit⟩ := polynomial f H R (bits_poly A.fit E)
  refine ⟨_,_,U,number H 0,?_⟩
  intro j g J G hj _
  have two := number H 2
  have T := A.get (plus H (plus H J two) (plus H G two))
  obtain ⟨h,F,le⟩ := polynomial f H R (budget_poly A.fit M T E)
  refine ⟨h,F,?_⟩
  rintro x k hk i rfl
  refine ⟨?_,(le i).trans hk⟩
  have lt := (fit i).trans (hj (f i))
  omega

open ClassicalInteraction
open TrialSubspace (Run estimateTicks_eq)
open RepairOperation (Exact label)
open TrialWireValid (start)
open EstimatorCircuit (slot exact_slot slot_serves)
open HeavySourceEstimate (estimator)
open ResponseSamplerData (Serves)

section Point
variable {p j g k : ℕ} {D : Device (2^p)}

def Space.run (A : Space D j g k) (w : ℕ) :
    Run (Option (Fin (2*(w+1)+1))) (2^(p+j+2+(g+2))) k (12*(w+1)+7) where
  plan := (slot D j g A.ok A.time w).plan
  bound := by rw [← estimateTicks_eq]; exact (slot D j g A.ok A.time w).bound

theorem Space.correct (A : Space D j g k) (w : ℕ) :
    Exact (start (p := p) rfl j g) (A.run w).plan (12*(w+1)+7) (estimator D.dilation w) := by
  unfold Space.run
  dsimp only
  rw [← estimateTicks_eq]
  exact exact_slot D A.ok A.time w

end Point

variable {s j g k w : Y → ℕ}

theorem serves (A : ∀ y, Space (D y) (j y) (g y) (k y))
    (H : Fits s v) (P : Num s v p) (J : Num s v j) (G : Num s v g)
    (K : Num s v k) (W : Num s v w) (E : Emits s v D) :
    Serves s v (fun y => ((A y).run (w y)).plan) (fun y => 12*(w y+1)+7) (fun _ => label) :=
  slot_serves (fun y => (A y).ok) (fun y => (A y).time) H P J G K W E

end
end OwfCommit.RecorderControllerBudget
