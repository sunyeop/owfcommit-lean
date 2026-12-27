import OwfCommit.Circuits.Printing.Frame
import OwfCommit.Circuits.Printing.Raw

/-!
# One printer for a self-delimiting adaptive port

The input to the uniform family is exactly the request consumed by
the adaptive program. The compiler requires no supplemental clock
tape when the public size is polynomial in the request length.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitDefer (Program Uniform)
open UniformTuringMachine (computes_iff)
open WordAlgorithmJoin (plus number)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {X : Type} {r q w s : X → ℕ} {u : X → Message}
  {A : ∀ x, Program (q x+w x) (s x)}

theorem Framed.print (I : Framed r u) (U : Uniform r u A) :
    ∃ (W : Writer) (F : Family), Clean W F ∧
      (∀ x, W.output (u x) = (deferred (A x)).packet.code) ∧
      (∀ x, q x+w x+s x+2 ≤ F.data (u x).length) ∧
      Poly r (fun x => F.size (u x).length) := by
  have T := WordAlgorithmPair.mk I.fits (plus I.fits
    (plus I.fits U.data U.records) (number I.fits 2)) (U.forward I.fits)
  obtain ⟨f,t,a⟩ := CircuitSimulatorMask.total (T.raise I.bound)
  let W : Writer := ⟨f,(computes_iff _).mpr t⟩
  obtain ⟨F,H⟩ := clean W
  have E : ∀ x, W.output (u x) = (deferred (A x)).packet.code := a
  refine ⟨W,F,H,E,?_,H.uniform.bounded.compose (a := fun x => (u x).length) I.fits⟩
  intro x
  have b := H.port (u x)
  rw [E] at b
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
    ((deferred (A x)).packet.size.trans b))

end
end OwfCommit.PrintedCircuit.Static
