import OwfCommit.Recording.Controller.Routines
import OwfCommit.Recording.ResponseSampler.Mass

/-! Reuse the sender programs when the measured slot routines need
additional registers initialized to zero. -/
namespace OwfCommit.RecorderControllerAdapt

open HeavyParentInstrument ClassicalInteraction MeasuredProgramPlan ResponseSamplerLink
open ResponseSamplerMass (Starts)
open RecorderControllerNative (slice)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {d D k t : ℕ} {X Y : Type} (e : Fin d ↪ Fin D)

def Preserves {X : Type} (P : Plan X d k) (R : Plan X D k) (t : ℕ) : Prop :=
  ∀ B, (eval R t [] B).submatrix e e = eval P t [] (fun y => (B y).submatrix e e)

theorem live {P : Plan (Option Y) d k} {R : Plan (Option Y) D k}
    {f : X → Y} {W : Program (Option X) d}
    (h : Preserves e P R t) (ok : Live (fun A B => A = B) (fun A B => A = B) f P t W) :
    Live (fun A B => A = slice e B) (fun A B => A = slice e B) f R t W := by
  intro A B ha hb hh
  have hz : (B none).submatrix e e = 0 := by rw [hb]; rfl
  exact (ok A (fun y => (B y).submatrix e e) ha hz hh).trans (h B).symm

open NativeSenderOpening ProverInstruments

theorem starts {p q : ℕ} (e : Fin (2^p) ↪ Fin (2^q))
    {P : Plan Unit (2^p) k} {R : Plan Unit (2^q) k}
    {ρ : State (2^p)} (he : e 0 = 0)
    (h : Preserves e P R t) (ok : Starts (fun A B => A = B) ρ P t) :
    Starts (fun A B => A = slice e B) ρ R t := by
  intro A B eq
  have u := ok A (B.submatrix e e) eq
  rw [← h (fun _ => B),Matrix.submatrix_apply,he] at u
  exact u

end
end OwfCommit.RecorderControllerAdapt
