import OwfCommit.Recording.RepairOperations.Control
import OwfCommit.Recording.ResponseSampler.Data

/-! Present the source controller to the enclosing adaptive scheduler. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open ResponseSamplerData (Serves Access Slots)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k T m l g : X → ℕ} {u : X → Word}
  {A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x)}

theorem serves (K : Computes r u (digits k))
    (D : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X),
      Access r u s v a → Driver (fun y => A (a y)) s v) :
    Serves r u (fun x => (A x).script.plan) (fun x => (A x).script.time) (fun _ b => [b]) where
  command a h R H _ := ((D a R).plan R.fit (h := h) ⟨R.get K,H.count,H.data⟩).gates
  output a h R H _ := ((D a R).plan R.fit (h := h) ⟨R.get K,H.count,H.data⟩).value

end
end OwfCommit.RepairOperation
