import V19EmitProofRequest
import V19EmitProofFair

/-! Controlled zero checks work for every full bit encoding, including
the padded coin. A unit grid in the majority filter uses no gates. -/
namespace OwfCommit.V19EmitProofZero

open Matrix SimulatorCost V19DecodeProofWalk
open V19EmitProofRequest V19EmitProofPacket V19EmitProofBank
open V19EmitProofProbe V19EmitProofPorts V19EmitProofHadamard V19EmitProofPulse
open V19ProbeProofEndpoint (suite)
open V19ProbeProofLoad (Address)
open V19EmitProofMoments (phase)
open V19EmitProofRepeat (zero)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {d pad n : ℕ}

theorem unit (E : Matrix (Space d) A ℂ) :
    Moves [] E (ports (fun _ : Unit => E)) (V19EmitProofBank.fair A Unit) := by
  unfold Moves
  rw [V19EmitProofPorts.fair]
  simp [run]

omit [Fintype B] in
theorem clean_entry (b : B) (x y : A × B) :
    (blank A b * (blank A b)ᴴ) x y =
      if x = y ∧ x.2 = b then 1 else 0 := by
  rcases x with ⟨a,h⟩
  rcases y with ⟨c,g⟩
  by_cases hh : h = b <;> by_cases gg : g = b
  · subst h g
    simp [Matrix.mul_apply,blank,bank,Matrix.one_apply]
  · simp [Matrix.mul_apply,blank,bank,hh,gg,Ne.symm gg]
  · simp [Matrix.mul_apply,blank,bank,hh]
  · simp [Matrix.mul_apply,blank,bank,hh]

omit [Fintype B] in
theorem entry (σ : B ≃ Bits n) (x y : A × B) :
    reflect (blank A (σ.symm (zero n))) x y =
      if x = y then (phase (V19ProbeProofZero.sign (σ x.2)) : ℂ) else 0 := by
  rw [reflect,Matrix.sub_apply,Matrix.add_apply,clean_entry,Matrix.one_apply]
  by_cases e : x = y
  · subst y
    by_cases h : σ x.2 = zero n <;>
      norm_num [V19ProbeProofZero.sign,phase,Equiv.eq_symm_apply,h]
  · simp [e]

def call (active : Bool) (u v : Address d) (t : Packet d) : Request d :=
  Request.gated suite.zeroMachine active u v t

attribute [local irreducible] V19ProbeProofUniform.SignMachine.Reads

theorem control (σ : B ≃ Bits n) (e : A × B → Bits d)
    (active : Bool) (u v : Address d) (t : Packet d)
    (room : (call active u v t).space ≤ pad)
    (b : Bool) (read : ∀ x, values t (e x) = List.ofFn (σ x.2))
    (ok : ∀ x, (V19ProbeProofLoad.read u (e x) &&
      (V19ProbeProofLoad.read v (e x) == active)) = b) :
    let E := place (fun x => V19ProbeProofLoad.blank (e x) pad)
    Moves ((call active u v t).word pad) E E
      (choice (reflect (blank A (σ.symm (zero n)))) b) := by
  apply Request.guard _ room e (fun x => V19ProbeProofZero.sign (σ x.2)) b _ _ (entry σ)
  intro x
  rw [← ok x]
  apply Request.reads
  rw [read x]
  exact suite.zero_ok n _

end
end OwfCommit.V19EmitProofZero
