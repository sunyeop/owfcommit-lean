import OwfCommit.Circuits.RowSynthesis.Pulse
import OwfCommit.Circuits.RowSynthesis.Enabled

/-! A reflection about a fair field is synthesized by addressed
Hadamards and one zero test. The same letters prepare the field. -/
namespace OwfCommit.RowSynthesisFair

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open RowSynthesisBank RowSynthesisHadamard RowSynthesisPorts RowSynthesisPulse
open RowSynthesisProbe RowSynthesisEnabled
open RowSynthesisWalsh (Field wires)
open scoped Classical Kronecker
noncomputable section
set_option maxHeartbeats 500000

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {q n : ℕ}

theorem cogram {l : Steps q} {E : Matrix (Space q) A ℂ} {U : Matrix A A ℂ}
    (ok : Moves l E E U) (iso : Eᴴ*E = 1) : U*Uᴴ = 1 := by
  have g : (run l)ᴴ * run l = 1 := Unitary.coe_star_mul_self
    (⟨run l,Matrix.mem_unitaryGroup_iff.mpr (run_unitary l)⟩ : Matrix.unitaryGroup (Space q) ℂ)
  unfold Moves at ok
  apply mul_eq_one_comm.mp
  have h := congrArg (fun M => Mᴴ * M) ok
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,
    ← Matrix.mul_assoc (run l)ᴴ (run l),iso,g,Matrix.one_mul] using h.symm

theorem motion {l : Steps q} {e : B → Matrix (Space q) A ℂ}
    {U : Matrix (A × B) (A × B) ℂ} {b : B}
    (ok : Moves l (ports e) (ports e) U)
    (init : U * blank A b = RowSynthesisBank.fair A B) :
    Moves l (e b) (ports e) (RowSynthesisBank.fair A B) := by
  have h := ok.act (blank A b)
  rw [extract,init] at h
  exact h

variable (σ : B ≃ Bits n) (e : B → A → Bits q) (a : Fin n → Fin q)
   (h : ∀ i, Field a (fun x => e (σ.symm x) i))

include h in
theorem prepare :
    Moves (wires a) (place (e (σ.symm fun _ => false)))
      (ports (fun x => place (e x))) (RowSynthesisBank.fair A B) :=
  motion (move σ e a h) (initialized σ (σ.apply_symm_apply _))

include h in
theorem mix (inj : Function.Injective fun x : A × B => e x.2 x.1)
    {v : Steps q} {x : Bool}
    (d : Moves v (ports (fun x => place (e x))) (ports (fun x => place (e x)))
      (choice (reflect (blank A (σ.symm fun _ => false))) x)) :
    Moves (around (backward (wires a)) v)
      (ports (fun x => place (e x))) (ports (fun x => place (e x)))
      (choice (reflect (RowSynthesisBank.fair A B)) x) :=
  by_basis (move σ e a h) (cogram (move σ e a h) (place_gram inj))
    (initialized σ (σ.apply_symm_apply _)) d

end
end OwfCommit.RowSynthesisFair
