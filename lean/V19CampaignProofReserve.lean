import V19RecordProofBudget
import V19ResponderProofPlacement
import V19ResponderProofResolve

/-! Choose both ancillary widths before choosing the common word length, and meet the two register requirements on exactly the same layout. -/
namespace OwfCommit.V19CampaignProofReserve

open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19UniformSender (interpreter)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofPlacement (Installation)
open V19ResponderProofResolve (input)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofGrowth (Poly)
open V19TargetProofSchedule (Num)
open V19RecordProofBudget (Budget)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word}

theorem dominate {z : X → ℕ} (H : Fits r u) (R : Num r u r) (Z : Poly r z) :
    ∃ y, Num r u y ∧ ∀ x, z x ≤ y x := by
  obtain ⟨a,b,p⟩ := Z
  exact ⟨_,times H (number H a) (power H (plus H R (number H 1)) b),p⟩

theorem meet {P Q : X → ℕ → ℕ → ℕ → Prop} {floor : X → ℕ}
    (H : Fits r u) (budget : Budget r u P) (other : Budget r u Q) (F : Num r u floor) :
    ∃ j g k, Num r u j ∧ Num r u g ∧ Num r u k ∧
      (∀ x, P x (j x) (g x) (k x)) ∧ (∀ x, Q x (j x) (g x) (k x)) ∧
      (∀ x, floor x ≤ k x) := by
  obtain ⟨j,g,J,G,reserve⟩ := budget.join other H
  obtain ⟨m,M,safe⟩ := reserve J G (fun _ => le_rfl) (fun _ => le_rfl)
  refine ⟨j,g,_,J,G,plus H M F,?_,?_,fun x => Nat.le_add_left _ _⟩
  · exact fun x => (safe x _ (Nat.le_add_right _ _)).1
  · exact fun x => (safe x _ (Nat.le_add_right _ _)).2

variable {d : ℕ → ℕ} {B : NativeTargetHash.Family} {I : Index B} {f : FunctionFamily d}
  {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
  {P Q : Domain I N → ℕ → ℕ → ℕ → Prop} {floor : Domain I N → ℕ}

theorem place (C : Code I) (A : Budget size message P)
    (provide : ∀ {j g k floor : Domain I N → ℕ},
      Num size message j → Num size message g → Num size message k →
      (∀ x, P x (j x) (g x) (k x)) → (∀ x, floor x ≤ k x) →
      ∃ U : Installation I f q a large floor, U.j = j ∧ U.g = g ∧ U.k = k)
    (terminal : Budget size message Q) (F : Num size message floor) :
    ∃ U : Installation I f q a large floor, ∀ x, Q x (U.j x) (U.g x) (U.k x) := by
  obtain ⟨j,g,k,J,G,K,v,w,H⟩ := meet (input C N).1 A terminal F
  obtain ⟨U,e₁,e₂,e₃⟩ := provide J G K v H
  exact ⟨U,by rw [e₁,e₂,e₃]; exact w⟩

end

end OwfCommit.V19CampaignProofReserve
