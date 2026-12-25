import V19EmitProofAnswer

/-! Correct clean response block, plus preservation of the entire
response space on the recorded target and fixed old scratch. -/
namespace OwfCommit.V19EmitProofAnswerLaw

open Matrix SimulatorCost V19DecodeProofWalk
open V19HeavyParentInstrument V19EmitProofField V19EmitProofFrames
open V19EmitProofLenses V19EmitProofLabels V19EmitProofCoin V19EmitProofPulse V19EmitProofPorts
open V19EmitProofCalls V19EmitProofPlaces V19EmitProofBallot V19EmitProofAnswer
open V19EmitProofProgram (Responds)
open V19EmitProofProjection (Label)
open V19EmitProofSupport (Keeps)
open V19EmitProofRepeat (zero)
open V19RowProofSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => V19CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "Y" => Bits (w+1)

theorem seed (y : Y) :
    Keeps (Set.range (answer S c n k pad y)) (V19EmitProofAnswer.seed S c n k pad) := by
  apply V19EmitProofStable.full
  rintro _ ⟨⟨⟨⟨⟨a,l⟩,s⟩,u⟩,⟨⟩⟩,rfl⟩
  have mv := V19EmitProofPulse.move (label w c) (fun m => panel S pad (ready c n k y u s m)) _
    (label_field S c n k pad y u s)
  have act := mv.thenDo (sender S c n k pad y u s)
  exact V19EmitProofStable.covered (e := coinPanel S c n k pad y u s)
    (f := coinPanel S c n k pad y u s) act (a,l) (fun x => ⟨(((x,s),u),()),rfl⟩)

variable (room : Enough S c n k pad)

include room in
theorem whole (o : Option Y) (y : Y) : Keeps (Set.range (answer S c n k pad y))
    (program S c n k pad o).word := by
  refine (seed S c n k pad y).append ?_
  refine V19EmitProofStable.stable (live S c n k pad y) (filter S c n k pad o)
    _ (answer_inj S c n k pad y) ?_ (fun _ => tests S c n k pad room o y)
    (G := 1) ?_ (tally S c n k pad room y)
  · intro z u
    exact ⟨_,V19EmitProofPulse.move bit (coinPanel S c n k pad y u) _ (choice_field S c n k pad y u)⟩
  · simp [Moves,filter,run]

open V19EmitProofBudget (probes width)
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
      exact V19EmitProofZero.unit _
    phase := tally S c N K pad room y
  }

end
end OwfCommit.V19EmitProofAnswerLaw
