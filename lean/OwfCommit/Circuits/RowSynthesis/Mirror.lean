import OwfCommit.Circuits.RowSynthesis.Enabled

/-! Only uncoupled sender basis changes and enabled Boolean signs are
needed for either controlled oracle. In the rewind test, the selector
chooses a projection reflection or a preparation reflection. -/
namespace OwfCommit.RowSynthesisMirror

open Matrix SimulatorCost ClassicalInteraction VerifierInputWalk HeavyParentInstrument
open RowSynthesisBank RowSynthesisPorts RowSynthesisEnabled RowSynthesisHadamard
open RowSynthesisProjection RowSynthesisCoin RowSynthesisPolar RowSynthesisProbe
open RowSynthesisFourier RowSynthesisDiagonal CHVFullSpaceNode
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {w d p : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (y : Bits (w+1))
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c

theorem record_gate (E : Bits w → Matrix (Space p) (Fin D) ℂ)
    (u v : Steps p) (x : Bool)
    (a : ∀ h, Moves u (E h) (E h) (gate P h))
    (b : ∀ h, Moves v (E h) (E h) (choice (sign P y h) x)) :
    Moves (around u v) (ports E) (ports E) (choice (oracle P y) x) := by
  have eq : choice (oracle P y) x = Matrix.blockDiagonal (fun h => choice (twist P y h) x) := by
    cases x
    · exact Matrix.blockDiagonal_one.symm
    · rfl
  rw [eq]
  apply Moves.group
  intro h
  rw [twist_factor]
  exact guarded (a h) (gate_cogram P h) (b h)

def response (row test blank : Steps p) := test ++ around (backward row) blank

theorem response_gate (E : Bool → Matrix (Space p) (Fin D × L) ℂ)
    (u v z : Steps p) (x : Bool)
    (a : ∀ b, Moves u (E b) (E b) (Matrix.blockDiagonal (row P c)))
    (hit : ∀ b, Moves v (E b) (E b) (choice (accept P c y + accept P c y - 1) (x && !b)))
    (blank : ∀ b, Moves z (E b) (E b)
      (choice (reflect (RowSynthesisBank.fair (Fin D) L)) (x && b))) :
    Moves (response u v z) (ports E) (ports E)
      (choice (Matrix.blockDiagonal (pair P c y).oracle) x) := by
  have eq : choice (Matrix.blockDiagonal (pair P c y).oracle) x =
      Matrix.blockDiagonal (fun b => choice ((pair P c y).oracle b) x) := by
    cases x
    · exact Matrix.blockDiagonal_one.symm
    · rfl
  rw [eq]
  apply Moves.group
  intro b
  have g : Matrix.blockDiagonal (row P c) * (Matrix.blockDiagonal (row P c))ᴴ = 1 :=
    mul_eq_one_comm.mp (block_gram _ (fun l : L => gate_gram P l.1))
  have h := by_basis (a b) g
    (show Matrix.blockDiagonal (row P c) * RowSynthesisBank.fair (Fin D) L =
      (pair P c y).J from rfl) (blank b)
  have term := (hit b).thenDo h
  have target : choice ((pair P c y).oracle b) x =
      choice (reflect (pair P c y).J) (x && b) *
        choice (accept P c y + accept P c y - 1) (x && !b) := by
    cases x <;> cases b <;> simp [choice,Pair.oracle]
    rfl
  rw [target]
  exact term

end
end OwfCommit.RowSynthesisMirror
