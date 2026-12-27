import OwfCommit.Circuits.RowSynthesis.Grid
import OwfCommit.Circuits.RowSynthesis.Mirror
import OwfCommit.Circuits.RowSynthesis.Program

/-! Physical correction filter. Every query uses an independent data
bit and a shared row. The dyadic correction grid has its own field. -/
namespace OwfCommit.RowSynthesisGather

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open HeavyParentInstrument RowSynthesisField RowSynthesisFrames
open RowSynthesisWiring RowSynthesisLenses RowSynthesisLabels
open RowSynthesisCoin RowSynthesisPulse RowSynthesisPorts
open RowSynthesisCalls RowSynthesisPlaces RowSynthesisGrid
open RowSynthesisHistory (Tests)
open RowSynthesisProgram (Body)
open RowSynthesisWalsh (Field)
open RowSynthesisFourier (oracle)
open RowSynthesisEnabled (around step)
open RowSynthesisHadamard (choice)
open RowSynthesisRepeat (zero)
open RowSynthesisProbe (reflect walk)
open RowSynthesisClean (Code)
open RowOperatorSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable (p j w : ℕ) (c : Coin) (n k pad : ℕ)

def mixRow := RowSynthesisWalsh.wires (coordinates p j pad (probe w c.bits n k))
def mixGrid := RowSynthesisWalsh.wires (coordinates p j pad (finalGrid w c.bits n k))
def mixBit (i : Fin n) := [stepOf (.h (coordinates p j pad (history w c.bits n k) i))]
def reflectRow (i : Fin n) :=
  around (backward (mixRow p j w c n k pad))
    ((clearRow p j w c n k (enableRecord p j w c n k i)).word pad)

end

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "Y" => Bits (w+1)
local notation "Z" => Fin (2^k) × Bool
local notation "A₁" => Fin D × Bits w
local notation "W" => p+j+total w c.bits n k+2+pad

def send := body S pad (probe w c.bits n k)
def controlled (i : Fin n) := around (send S c n k pad)
    ((testTwist S c n k (enableRecord p j w c n k i)).word pad)

def filter : Code W n where
  prepare := mixRow p j w c n k pad
  test i := step (mixBit p j w c n k pad i) (controlled S c n k pad i)
    (reflectRow p j w c n k pad i)
  grid := mixGrid p j w c n k pad
  phase := (compareGrid p j w c n k).word pad

def blank (k : ℕ) := (grid k).symm (zero (k+1))

def bank (y : Y) (z : Z) (x : A₁ × Bits n) :=
  hold S c n k pad y z x.2 x.1

theorem row_field (y : Y) (z : Z) (v : Bits n) (i : Fin D) :
    Field (coordinates p j pad (probe w c.bits n k))
      (fun h => panel S pad (saved c n k y z v h) i) :=
  window S pad _ _ (probe_field _ _ _ _ _ _) _

theorem bit_field (y : Y) (z : Z) (a : A₁) :
    Field (coordinates p j pad (history w c.bits n k))
      (fun v => hold S c n k pad y z v a) :=
  window S pad _ _ (history_field _ _ _ _ _ _) _

theorem grid_field (y : Y) (x : A₁ × Bits n) :
    Field (coordinates p j pad (finalGrid w c.bits n k))
      (fun z => bank S c n k pad y ((grid k).symm z) x) := by
  simp only [bank,hold,saved,Equiv.apply_symm_apply]
  exact window S pad _ _ (RowSynthesisFrames.grid_field _ _ _ _ _ _ _) _

theorem row_inj (y : Y) (z : Z) (v : Bits n) :
    Function.Injective (hold S c n k pad y z v) := by
  intro a b eq
  have h : ((a,v),z) = ((b,v),z) := capture_inj S c n k pad y eq
  exact (Prod.mk.inj (Prod.mk.inj h).1).1

theorem start (y : Y) :
    Moves (mixRow p j w c n k pad)
      (place (bare S c n k pad y))
      (place (hold S c n k pad y (blank k) (zero n)))
      (RowSynthesisBank.fair (Fin D) (Bits w)) := by
  have h := RowSynthesisFair.prepare (Equiv.refl (Bits w))
    (fun b => panel S pad (saved c n k y (blank k) (zero n) b)) _
    (row_field S c n k pad y (blank k) (zero n))
  have eq : saved c n k y (blank k) (zero n) (zero w) = before c n k y := by
    simp only [saved,blank,Equiv.apply_symm_apply]
    rfl
  change Moves _ (place (panel S pad (saved c n k y (blank k) (zero n) (zero w)))) _ _ at h
  rw [eq] at h
  exact h

theorem share (y : Y) :
    Moves (mixGrid p j w c n k pad) (place (bank S c n k pad y (blank k)))
      (place (capture S c n k pad y)) (RowSynthesisBank.fair (A₁ × Bits n) (Z)) :=
  RowSynthesisFair.prepare (grid k) (bank S c n k pad y) _ (grid_field S c n k pad y)

variable (room : Enough S c n k pad)

include room in
theorem reflect_row (y : Y) (z : Z) (i : Fin n) (v : Bits n) :
    let E := place (hold S c n k pad y z v)
    Moves (reflectRow p j w c n k pad i) E E
      (choice (reflect (RowSynthesisBank.fair (Fin D) (Bits w))) (v i)) :=
  RowSynthesisFair.mix (Equiv.refl (Bits w)) (fun h => panel S pad (saved c n k y z v h)) _
    (row_field S c n k pad y z v) (row_inj S c n k pad y z v)
    (clear S c n k pad room y z i v)

include room in
theorem action (y : Y) (z : Z) (i : Fin n) (v : Bits n) :
    let E := place (hold S c n k pad y z v)
    Moves (controlled S c n k pad i) E E (choice (oracle P y) (v i)) := by
  refine RowSynthesisMirror.record_gate P y
    (fun h => place (panel S pad (saved c n k y z v h))) (send S c n k pad)
    ((testTwist S c n k (enableRecord p j w c n k i)).word pad)
    (v i) ?_ (twist S c n k pad room y z i v)
  intro h
  have mv := applies S pad (saved c n k y z v h) (probe w c.bits n k)
  rw [show saved c n k y z v h ∘ probe w c.bits n k = h from probe_at ..] at mv
  exact mv

include room in
theorem tests (y : Y) (z : Z) :
    Tests (walk (oracle P y) (RowSynthesisBank.fair (Fin D) (Bits w)))
      (fun v => place (hold S c n k pad y z v)) (filter S c n k pad).test := by
  refine RowSynthesisEnabled.tests (h := mixBit p j w c n k pad)
    (body := controlled S c n k pad) (mix := reflectRow p j w c n k pad)
    ?_ (action S c n k pad room y z) (reflect_row S c n k pad room y z)
  intro i v
  exact bit_move (fun b => hold S c n k pad y z (Function.update v i b)) _
    (fun a x b => point (bit_field S c n k pad y z a) i v x b)

include room in
theorem preserves (y : Y) :
    RowSynthesisSupport.Keeps (Set.range (capture S c n k pad y)) (filter S c n k pad).word := by
  refine RowSynthesisStable.stable (hold S c n k pad y) (filter S c n k pad)
    _ (capture_inj S c n k pad y) ?_ (tests S c n k pad room y)
    (RowSynthesisPulse.move (grid k) (bank S c n k pad y) _ (grid_field S c n k pad y))
    (tally S c n k pad room y)
  intro z v
  exact ⟨_,RowSynthesisPulse.move (Equiv.refl (Bits w))
    (fun h => panel S pad (saved c n k y z v h)) _ (row_field S c n k pad y z v)⟩

end
end OwfCommit.RowSynthesisGather
