import OwfCommit.Circuits.RowSynthesis.Places
import OwfCommit.Circuits.RowSynthesis.Calls

/-! Exact Record diagonals, for every value of the correction grid.
In particular, the twist is controlled only by the current history bit. -/
namespace OwfCommit.RowSynthesisGrid

open Matrix HeavyParentInstrument RowSynthesisField RowSynthesisFrames
open RowSynthesisLenses RowSynthesisLabels RowSynthesisCoin
open RowSynthesisPulse RowSynthesisPorts RowSynthesisCalls RowSynthesisPlaces
open RowSynthesisRequest RowSynthesisMark
open RowSynthesisPacket (values)
open RowSynthesisProbe (reflect)
open RowSynthesisHadamard (blank choice)
open RowSynthesisRepeat (zero)
open PhaseProbeEndpoint (suite)
open RowOperatorSpec (Setup)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] PhaseProbeUniform.SignMachine.Reads

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "Y" => Bits (w+1)
local notation "Z" => Fin (2^k) × Bool
local notation "A₁" => Fin D × Bits w

theorem grid_label (y : Y) (z : Z) (v : Bits n) (h : Bits w) :
    saved c n k y z v h ∘ ((more k 1).trans (finalGrid w c.bits n k)) = (basis k).symm z.1 := by
  funext i
  change (saved c n k y z v h ∘ finalGrid w c.bits n k) (Fin.castAdd 1 i) = _
  rw [saved,grid_at]
  exact Fin.append_left _ _ _

theorem grid_coin (y : Y) (z : Z) (v : Bits n) (h : Bits w) :
    saved c n k y z v h (finalGrid w c.bits n k (Fin.natAdd k (0:Fin 1))) = z.2 := by
  change (saved c n k y z v h ∘ finalGrid w c.bits n k) (Fin.natAdd k (0:Fin 1)) = _
  rw [saved,grid_at]
  exact Fin.append_right ((basis k).symm z.1) (bit z.2) (0:Fin 1)

theorem fires (y : Y) (z : Z) (v : Bits n) (h : Bits w) (x : Fin D) (i : Fin n) :
    PhaseProbeLoad.read (enableRecord p j w c n k i) (data S (saved c n k y z v h) x) = v i := by
  rw [enableRecord,atWire_eq,saved]
  exact congrFun (history_at ..) i

variable (room : Enough S c n k pad)

include room in
theorem clear (y : Y) (z : Z) (i : Fin n) (v : Bits n) :
    let E := place (hold S c n k pad y z v)
    Moves ((clearRow p j w c n k (enableRecord p j w c n k i)).word pad) E E
      (choice (reflect (blank (Fin D) (zero w))) (v i)) := by
  refine RowSynthesisZero.control (Equiv.refl (Bits w))
    (fun x : A₁ => data S (saved c n k y z v x.2) x.1) false
    (enableRecord p j w c n k i) (Sum.inl false)
    (span p j (probe w c.bits n k)) (room.probe _) (v i) ?_ ?_
  · intro x
    rw [span_eq,saved,probe_at]
    rfl
  · intro x
    rw [fires]
    cases v i <;> rfl

include room in
theorem twist (y : Y) (z : Z) (i : Fin n) (v : Bits n) (h : Bits w) :
    let E := place (panel S pad (saved c n k y z v h))
    Moves ((testTwist S c n k (enableRecord p j w c n k i)).word pad) E E
      (choice (RowSynthesisDiagonal.sign P y h) (v i)) := by
  let f := fun x => PhaseProbePredicate.twist y h (RowSynthesisDiagonal.reply P x)
  refine Request.guard _ (room.twist (enableRecord p j w c n k i))
    (data S (saved c n k y z v h)) f (v i) ?_ _ (RowSynthesisDiagonal.sign_entry P y h)
  intro x
  have test := Request.reads suite.twistMachine false (enableRecord p j w c n k i) (Sum.inl false)
    (RowSynthesisPacket.twist (span p j (target w c.bits n k)) (span p j (probe w c.bits n k))
      (output S))
    (data S (saved c n k y z v h) x) (b := f x) (by
      rw [RowSynthesisPacket.twist_eq _ _ _ _ y h (by rw [span_eq,saved,target_at])
        (by rw [span_eq,saved,probe_at]),output_eq]
      exact suite.twist_ok _ _ _ _)
  rw [fires] at test
  have eq : (v i && (PhaseProbeLoad.read (.inl false) (data S (saved c n k y z v h) x) == false)) =
      v i := by cases v i <;> rfl
  rw [eq] at test
  exact test

include room in
theorem tally (y : Y) :
    let E := place (capture S c n k pad y)
    Moves ((compareGrid p j w c n k).word pad) E E (mark (A₁) (@testSign n c (2^k))) := by
  let e := fun x : (A₁ × Bits n) × Z => data S (saved c n k y x.2 x.1.2 x.1.1.2) x.1.1.1
  refine Request.phase_action _ room.grid e (fun x => testSign c (2^k) x.1.2 x.2) ?_ _
    (RowSynthesisDiagonal.mark_entry _)
  intro x
  dsimp only [compareGrid,e]
  rw [RowSynthesisPacket.grid_eq c k _ _ _ _ x.1.2 x.2 (by rw [span_eq,saved,history_at])
    (by rw [span_eq,grid_label]) (by rw [atWire_eq,grid_coin])]
  exact suite.grid_ok _ _ _ _ _

include room in
theorem seed (h : Bits w) :
    let a := before c n k (Fin.cons true h)
    let E := place (panel S pad a)
    Moves ((initial S c n k).word pad) E E (RowSynthesisDiagonal.sign P (zero _) h) := by
  let f := fun x => PhaseProbePredicate.twist (zero _) h (RowSynthesisDiagonal.reply P x)
  refine Request.phase_action _ room.initial (data S (before c n k (Fin.cons true h))) f ?_ _
    (RowSynthesisDiagonal.sign_entry P (zero _) h)
  intro i
  dsimp only [initial]
  rw [RowSynthesisPacket.twist_eq _ _ _ _ (zero _) h (RowSynthesisPacket.values_literal _ _)
    (by rw [span_eq,before,fourier_at,Fin.tail_cons]),output_eq]
  exact suite.twist_ok _ _ _ _

end
end OwfCommit.RowSynthesisGrid
