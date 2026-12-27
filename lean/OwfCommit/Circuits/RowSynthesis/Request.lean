import OwfCommit.Circuits.RowSynthesis.Packet

/-! Addressed sign calls. A finite family reserves one
common suffix. Summing the individual widths gives an explicit bound
and a proof that each call has sufficient workspace. -/
namespace OwfCommit.RowSynthesisRequest

open Matrix SimulatorCost VerifierInputWalk PhaseProbeLoad
open RowSynthesisPacket (Packet values actual)
open PhaseProbeUniform (SignMachine)
open PhaseProbeEndpoint (Paired)
open PhaseProbePhase (q)
open RowSynthesisMoments (phase)
open RowSynthesisPulse RowSynthesisPorts RowSynthesisHadamard
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

structure Request (d : ℕ) where
  signer : SignMachine
  input : Packet d

namespace Request
variable {d pad : ℕ}

def space (R : Request d) := q R.signer.machine R.input.length

def word (R : Request d) (pad : ℕ) : Steps (d+pad) :=
  if h : R.space ≤ pad then padded R.signer R.input.get h else []

def total {I : Type} [Fintype I] (R : I → Request d) := ∑ i, (R i).space

theorem enough {I : Type} [Fintype I] (R : I → Request d) (i : I) :
    (R i).space ≤ total R :=
  Finset.single_le_sum (f := fun j => (R j).space) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

variable {A : Type} [Fintype A] [DecidableEq A]
    (R : Request d) (room : R.space ≤ pad)
    (e : A → Bits d) (f : A → Bool)

include room in
theorem phase_action (h : ∀ x, R.signer.Reads (values R.input (e x)) (f x))
    (D : Matrix A A ℂ) (entry : ∀ x y, D x y = if x = y then (phase (f x) : ℂ) else 0) :
    let E := place (fun x => PhaseProbeLoad.blank (e x) pad)
    Moves (R.word pad) E E D := by
  rw [word,dite_eq_left room]
  exact RowSynthesisPhase.action R.signer R.input.get room e f
    (fun x => by rw [actual]; exact h x) D entry

include room in
theorem guard (b : Bool)
    (h : ∀ x, R.signer.Reads (values R.input (e x)) (b && f x))
    (D : Matrix A A ℂ) (entry : ∀ x y, D x y = if x = y then (phase (f x) : ℂ) else 0) :
    let E := place (fun x => PhaseProbeLoad.blank (e x) pad)
    Moves (R.word pad) E E (choice D b) := by
  rw [word,dite_eq_left room]
  exact RowSynthesisPhase.enabled R.signer R.input.get room e f b
    (fun x => by rw [actual]; exact h x) D entry

def gated (S : Paired) (active : Bool) (probe select : Address d) (p : Packet d) : Request d :=
  ⟨S.enabled,RowSynthesisPacket.control active probe select p⟩

theorem reads (S : Paired) (active : Bool) (probe select : Address d) (p : Packet d)
    (x : Bits d) {b : Bool} (ok : S.plain.Reads (values p x) b) :
    let R := gated S active probe select p
    R.signer.Reads (values R.input x)
      ((PhaseProbeLoad.read probe x && (PhaseProbeLoad.read select x == active)) && b) := by
  dsimp only [gated]
  rw [RowSynthesisPacket.values_control]
  exact S.controls _ _ ok _ _

end Request
end
end OwfCommit.RowSynthesisRequest
