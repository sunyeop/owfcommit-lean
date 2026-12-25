import V19EmitProofPulse
import V19ProbeProofLoadPad
import V19ProbeProofEndpoint

/-! Exact implementation of a Boolean diagonal on a data prefix.
Literal and addressed packet bits use the same reusable clean work area. -/
namespace OwfCommit.V19EmitProofPhase

open Matrix SimulatorCost V19EmitProofPulse V19EmitProofPorts
open V19ProbeProofUniform (SignMachine)
open V19ProbeProofLoad (Address packet padded padded_entry blank)
open V19ProbeProofPhase (q)
open V19EmitProofMoments (phase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000

variable {A : Type} [Fintype A] [DecidableEq A] {d m s : ℕ}
    (S : SignMachine) (a : Fin m → Address d) (room : q S.machine m ≤ s)
    (e : A → Bits d)

theorem action (f : A → Bool) (h : ∀ x, S.Reads (packet a (e x)) (f x))
    (D : Matrix A A ℂ)
    (entry : ∀ x y, D x y = if x = y then (phase (f x) : ℂ) else 0) :
    let E := place (fun x => blank (e x) s)
    Moves (padded S a room) E E D := by
  unfold Moves
  ext i x : 1
  simp only [Matrix.mul_apply,place,V19EmitProofWalsh.ket,entry,mul_ite,
    mul_one,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    padded_entry S a room _ (h x)]
  split <;> simp

theorem enabled (f : A → Bool) (b : Bool)
    (h : ∀ x, S.Reads (packet a (e x)) (b && f x))
    (D : Matrix A A ℂ)
    (entry : ∀ x y, D x y = if x = y then (phase (f x) : ℂ) else 0) :
    let E := place (fun x => blank (e x) s)
    Moves (padded S a room) E E (V19EmitProofHadamard.choice D b) := by
  apply action S a room e (fun x => b && f x) h
  intro x y
  cases b
  · simp [V19EmitProofHadamard.choice,phase,Matrix.one_apply]
  · exact entry x y

end
end OwfCommit.V19EmitProofPhase
