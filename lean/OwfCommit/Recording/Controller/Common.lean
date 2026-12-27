import OwfCommit.Recording.Controller.Place
import OwfCommit.Recording.Controller.Budget
import OwfCommit.Hashing.TargetReduction.Calibration

/-!
# Common resource bounds for the recording controller

For a sufficiently large cutoff, choose two admissible workspace widths. Adding any uniformly
specified minimum to the resulting time bound gives an installation that meets this minimum.
-/
namespace OwfCommit.RecorderControllerFull

open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerPlacement (Installation Available)
open TargetReductionRequest (cutoff)
open TargetReductionSchedule (Num)
open RecorderControllerBudget (Budget)
open WordAlgorithmJoin (plus)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)

def Common : Prop :=
  ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    ∃ (large : cutoff I f ≤ M) (P : Domain I M → ℕ → ℕ → ℕ → Prop),
      Budget size message P ∧ ∀ {j g k floor : Domain I M → ℕ},
        Num size message j → Num size message g → Num size message k →
        (∀ x, P x (j x) (g x) (k x)) → (∀ x, floor x ≤ k x) →
        ∃ B : Installation I f q a large floor, B.j = j ∧ B.g = g ∧ B.k = k

theorem available (C : Code I) (A : Common I f q a) : Available I f q a := by
  obtain ⟨N,next⟩ := A
  obtain ⟨large,P,⟨j,g,J,G,h⟩,use⟩ := next N le_rfl
  obtain ⟨t,T,ok⟩ := h J G (fun _ => le_rfl) (fun _ => le_rfl)
  have H := (TargetReductionCalibration.input I N C).1
  refine ⟨N,large,?_⟩
  intro floor low
  obtain ⟨B,_⟩ := use (floor := floor) J G (plus H low T)
    (fun x => ok x _ (Nat.le_add_left _ _)) (fun _ => Nat.le_add_right _ _)
  exact ⟨B⟩

end
end OwfCommit.RecorderControllerFull
