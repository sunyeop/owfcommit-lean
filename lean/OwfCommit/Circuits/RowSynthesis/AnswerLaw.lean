import OwfCommit.Circuits.RowSynthesis.Answer

/-! Correct clean response block, plus preservation of the entire
response space on the recorded target and fixed old scratch. -/
namespace OwfCommit.RowSynthesisAnswerLaw

open Matrix SimulatorCost VerifierInputWalk
open HeavyParentInstrument RowSynthesisField RowSynthesisFrames
open RowSynthesisLenses RowSynthesisLabels RowSynthesisCoin RowSynthesisPulse RowSynthesisPorts
open RowSynthesisCalls RowSynthesisPlaces RowSynthesisBallot RowSynthesisAnswer
open RowSynthesisProgram (Responds)
open RowSynthesisProjection (Label)
open RowSynthesisSupport (Keeps)
open RowSynthesisRepeat (zero)
open RowOperatorSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "Y" => Bits (w+1)

theorem seed (y : Y) :
    Keeps (Set.range (answer S c n k pad y)) (RowSynthesisAnswer.seed S c n k pad) := by
  apply RowSynthesisStable.full
  rintro _ ⟨⟨⟨⟨⟨a,l⟩,s⟩,u⟩,⟨⟩⟩,rfl⟩
  have mv := RowSynthesisPulse.move (label w c) (fun m => panel S pad (ready c n k y u s m)) _
    (label_field S c n k pad y u s)
  have act := mv.thenDo (sender S c n k pad y u s)
  exact RowSynthesisStable.covered (e := coinPanel S c n k pad y u s)
    (f := coinPanel S c n k pad y u s) act (a,l) (fun x => ⟨(((x,s),u),()),rfl⟩)

variable (room : Enough S c n k pad)

include room in
theorem whole (o : Option Y) (y : Y) : Keeps (Set.range (answer S c n k pad y))
    (program S c n k pad o).word := by
  refine (seed S c n k pad y).append ?_
  refine RowSynthesisStable.stable (live S c n k pad y) (filter S c n k pad o)
    _ (answer_inj S c n k pad y) ?_ (fun _ => tests S c n k pad room o y)
    (G := 1) ?_ (tally S c n k pad room y)
  · intro z u
    exact ⟨_,RowSynthesisPulse.move bit (coinPanel S c n k pad y u) _ (choice_field S c n k pad y u)⟩
  · simp [Moves,filter,run]

open RowSynthesisBudget (probes width)
variable (r : ℕ)
local notation "N" => probes c r
local notation "K" => width c r

def proof (room : Enough S c N K pad) (o : Option Y) (y : Y) :
    Responds P c r (program S c N K pad o) (o.getD y)
      (place (bare S c N K pad y)) (fun l => place (offer S c N K pad y l)) where
  seed := start S c N K pad y
  filter := {
    probe := fun u => place (live S c N K pad y () u)
    view := fun _ => ports (fun u => place (live S c N K pad y () u))
    iso := by
      let _ : DecidableEq (((Fin D × L) × Bool) × Bits N) := fun x y => instDecidableEqProd x y
      exact place_gram (answer_inj S c N K pad y)
    start := start_choice S c N K pad y (zero N)
    tests := tests S c N K pad room o y
    share := by
      let _ : DecidableEq (((Fin D × L) × Bool) × Bits N) := fun x y => instDecidableEqProd x y
      exact RowSynthesisZero.unit _
    phase := tally S c N K pad room y
  }

end
end OwfCommit.RowSynthesisAnswerLaw
