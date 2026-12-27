import OwfCommit.Strings.Cut

/-! An intermediate send keeps the completed sessions and index intact.
Only the new control and the measured private state change. -/
namespace OwfCommit.StringCommitment

open StringController (Move MoveReady)
open ArgumentImplementationCode (Block)
open ArgumentImplementationSeed (pad)
open ArgumentImplementationPhysical (action select circuit)
open ArgumentImplementationPad (extend widen run_exact)
open SharedOpeningProgram (Hardware)
open ProverInitializationLaunch (write decode_write)
open ProverInitializationScript (Script)
open ProverInitializationSend (Reply)
open SharedOpening (decodeReport)
open HeavyParentInstrument (Program)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

variable {m : ℕ → ℕ}

def move (P : BitProtocol) (A : Sender m) (k : ℕ → ℕ) (y : Middle P A) :
    Move (A.width y.n + k y.n) where
  block := pad (A.send y.n y.q.history y.q.x.2) (k y.n)
  reply i :=
    let z := A.report y.n y.q.history y.q.x.2 i
    write (some (z.1,pack y.q.i.val (y.q.x.1,z.2)))

theorem move_run {P : BitProtocol} {A : Sender m} {k : ℕ → ℕ} (a : Uniform A)
    (y : Middle P A) (B : Hardware) (seed : Block (A.width y.n + k y.n))
    (H : MoveReady B y.n y.j y.q.t y.q.bytes (move P A k y)) (ρ : Memory A y.n) :
    let C := circuit B y.n ⟨A.width y.n + k y.n,seed.word⟩
    (C.send y.j y.q.t y.q.bytes).run (extend (A.width y.n) (k y.n) ρ) =
      step P A y.n (k y.n) y.q ρ := by
  let W := (A.send y.n y.q.history y.q.x.2).word
  let f := fun i : Fin (2^W.env) =>
    let z := A.report y.n y.q.history y.q.x.2 i
    (some (z.1,pack y.q.i.val (y.q.x.1,z.2)) : Reply)
  have fit : W.env ≤ space P A y.n :=
    (a.env y.n y.q.history y.q.x.2).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  change (action B y.n (select B y.n (2^(A.width y.n + k y.n))
    (.send y.n y.j y.q.t y.q.bytes))).run _ = _
  rw [H.run]
  change ((widen W (k y.n)).record (fun i => decodeReport (write (f i)))).run _ = _
  simp only [decode_write]
  rw [run_exact W _ (fun _ => rfl),← Program.run_send,step,issue,Script.call_run _ _ fit]
  simp only [Program.run,PMF.map_comp]
  rfl

end
end OwfCommit.StringCommitment
