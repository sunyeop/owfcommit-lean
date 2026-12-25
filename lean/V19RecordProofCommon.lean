import V19RecordProofPlace
import V19RecordProofBudget
import V19TargetProofCalibration

namespace OwfCommit.V19RecordProofFull

open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofPlacement (Installation Available)
open V19TargetProofRequest (cutoff)
open V19TargetProofSchedule (Num)
open V19RecordProofBudget (Budget)
open V19RoutineProofJoin (plus)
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
  have H := (V19TargetProofCalibration.input I N C).1
  refine ⟨N,large,?_⟩
  intro floor low
  obtain ⟨B,_⟩ := use (floor := floor) J G (plus H low T)
    (fun x => ok x _ (Nat.le_add_left _ _)) (fun _ => Nat.le_add_right _ _)
  exact ⟨B⟩

end
end OwfCommit.V19RecordProofFull
