import OwfCommit.Opening.TerminalCircuit.Local

/-! Unused trailing wires do not affect a terminal opening experiment. -/
namespace OwfCommit.TerminalCircuitPad

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open TerminalCircuitArm (Coord desc)
open TerminalCircuitLocal (Test)
open TerminalCircuitView (View)
open TerminalCircuitPack (slot desc_slot blank desc_blank read_slot drop_slot run_lift blank_trans)
open CHVBranchTransport (embed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

variable {p k : ℕ} (T : Test p) (h : T.q ≤ k)

def pad : Test p where
  q := k
  fits := T.fits.trans h
  prepare := TerminalCircuitPack.lift h T.prepare
  read := TerminalCircuitPack.lift h T.read
  label i := T.label (TerminalCircuitPack.read T.q i)
  accept i := T.accept (TerminalCircuitPack.read T.q i)

theorem columns : (pad T h).columns = insert (blank h) * T.columns := by
  change run (TerminalCircuitPack.lift h T.prepare) * insert (blank (T.fits.trans h)) = _
  rw [← blank_trans T.fits h,← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc]
  rw [show run (TerminalCircuitPack.lift h T.prepare) * insert (blank h) =
      insert (blank h) * run T.prepare from run_lift _ _ _ _,Matrix.mul_assoc]
  rfl

theorem embeds : View.Embeds (pad T h).view T.view (blank h) (blank h) := by
  refine ⟨run_lift _ _ _ _,?_,?_⟩
  · intro i
    change T.label (TerminalCircuitPack.read T.q (blank h i)) = T.label i
    rw [blank,read_slot]
  · intro i
    change T.accept (TerminalCircuitPack.read T.q (blank h i)) = T.accept i
    rw [blank,read_slot]

theorem score (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (σ : Operator (2^p)) :
    (pad T h).score P n t b σ = T.score P n t b σ := by
  rw [Test.score,columns]
  have eq : embed (insert (blank h) * T.columns) σ =
      embed (insert (blank h)) (embed T.columns σ) := by
    simp only [embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [eq]
  exact (embeds T h).score P n t b _

end
end OwfCommit.TerminalCircuitPad
