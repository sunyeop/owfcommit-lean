import OwfCommit.Circuits.Printing.ExactRows
import OwfCommit.Circuits.Printing.Hardware

/-!
# Pathwise correspondence before classical control continues

The continuation may be nonlinear. It only needs to send an impossible
outcome to zero. In particular the identity of the surviving private
and reference matrix holds separately on each branch.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CircuitContinuation (After follow)
open FreshAncilla (action results)
open CircuitDefer (Program Valid)
open CircuitSimulatorSource (act)
open FiniteGateSet (basis)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

variable {q w s r : ℕ} {v : Message} {F : Family} {W : Writer}
  {A : Program (q+w) s} (h : Clean W F)
  (a : W.output v = (deferred A).packet.code) (e : q+w+s+2 ≤ F.data v.length)
  (ok : Valid A) (out : Bits (w+s) → Message)

include h a in
theorem Clean.branch (i : Fin (2^w * 2^s)) (ρ : JointOperator (2^q) r) :
    act (F.K v.get (F.reduced (grouping q w s) e) (F.liftRow e i)) ρ =
      (action A ok (decodeReport ∘ out)).instrument.branch i ρ := by
  rw [h.lifted a e ok]
  simp only [action,Instrument.branch,Finset.univ_unique,Finset.sum_singleton]
  rfl

include h a in
theorem Clean.correspond (K : After (2^q) r) (z : ∀ t, K t 0 = 0) (ρ : JointOperator (2^q) r) :
    F.followAll v (F.reduced (grouping q w s) e) (out ∘ F.observe e) K ρ =
      follow (action A ok (decodeReport ∘ out)) K ρ := by
  let f (b : Fin (2^F.extra v.length q)) :=
    K (decodeReport (out (F.observe e ((basis _).symm b))))
      (act (F.K v.get (F.reduced (grouping q w s) e) b) ρ)
  have restrict : (∑ b, f b) = ∑ b ∈ Finset.univ.image (F.liftRow e), f b := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ miss
    have bad : b ∉ Set.range (F.liftRow e) := by
      rintro ⟨i,rfl⟩
      exact miss (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    unfold f
    rw [h.zero a e ok b bad]
    simp [act,z]
  change (∑ b, f b) = _
  rw [restrict,Finset.sum_image (F.liftRow e).injective.injOn,follow]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [F.observe_lift e,h.branch a e ok out]
  rfl

end
end OwfCommit.PrintedCircuit.Static
