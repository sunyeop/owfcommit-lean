import OwfCommit.Circuits.RowSynthesis.Places
import OwfCommit.Circuits.RowSynthesis.Calls

/-! Reading the ready response field gives exactly the targeted
integer comparison, the two reflection controls, and the history vote. -/
namespace OwfCommit.RowSynthesisBallot

open Matrix HeavyParentInstrument RowSynthesisField RowSynthesisFrames
open RowSynthesisWiring RowSynthesisLenses RowSynthesisLabels
open RowSynthesisCoin RowSynthesisPulse RowSynthesisPorts
open RowSynthesisProjection (Label)
open RowSynthesisCalls RowSynthesisPlaces RowSynthesisRequest RowSynthesisMark
open RowSynthesisPacket (values)
open RowSynthesisProbe (reflect)
open RowSynthesisHadamard (blank choice)
open RowSynthesisRepeat (zero)
open PhaseProbeEndpoint (suite)
open RowOperatorSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] PhaseProbeUniform.SignMachine.Reads

section

variable {w : ℕ} (c : Coin) (n k : ℕ)
local notation "L" => Label w c
local notation "Y" => Bits (w+1)

theorem row_ready (y : Y) (u : Bits n) (s : Bool) (l : L) :
    ready c n k y u s l ∘ row w c.bits n k = l.1 := by
  rw [ready,row_at]
  change (fun i => Fin.append l.1 (ticket c l.2) (Fin.castAdd c.bits i)) = _
  simp

theorem serial_ready (y : Y) (u : Bits n) (s : Bool) (l : L) :
    ready c n k y u s l ∘ serial w c.bits n k = ticket c l.2 := by
  rw [ready,serial_at]
  change (fun i => Fin.append l.1 (ticket c l.2) (Fin.natAdd w i)) = _
  simp

end

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "Y" => Bits (w+1)
local notation "A₁" => Fin D × L
local notation "A₂" => (Fin D × L) × Bool

def coinData (y : Y) (u : Bits n) (s : Bool) (x : A₁) :=
  data S (ready c n k y u s x.2) x.1

def coinPanel (y : Y) (u : Bits n) (s : Bool) (x : A₁) :=
  panel S pad (ready c n k y u s x.2) x.1

theorem target_ready (o : Option Y) (y : Y) (u : Bits n) (s : Bool) (x : A₁) :
    values (goal p j w c n k o) (coinData S c n k y u s x) = List.ofFn (o.getD y) := by
  cases o with
  | some y' => exact RowSynthesisPacket.values_literal _ _
  | none =>
    rw [goal,coinData,span_eq,ready,target_at]
    rfl

theorem fires (y : Y) (u : Bits n) (s : Bool) (x : A₁) (i : Fin n) :
    PhaseProbeLoad.read (enableVote p j w c n k i) (coinData S c n k y u s x) = u i := by
  rw [enableVote,coinData,atWire_eq,ready]
  exact congrFun (votes_at ..) i

theorem chooses (y : Y) (u : Bits n) (s : Bool) (x : A₁) :
    PhaseProbeLoad.read (atWire p j (selector w c.bits n k 0)) (coinData S c n k y u s x) = s := by
  rw [coinData,atWire_eq,ready,selector_at]

variable (room : Enough S c n k pad)

include room in
theorem accept (o : Option Y) (y : Y) (i : Fin n) (u : Bits n) (s : Bool) :
    let E := place (coinPanel S c n k pad y u s)
    let G := RowSynthesisProjection.accept P c (o.getD y)
    Moves ((check S c n k o (enableVote p j w c n k i)).word pad) E E
      (choice (G + G - 1) (u i && !s)) := by
  let f := fun x : A₁ => PhaseProbePredicate.reject c (o.getD y) x.2.1 x.2.2
    (RowSynthesisDiagonal.reply P x.1)
  refine Request.guard _ (room.projection o (enableVote p j w c n k i))
    (coinData S c n k y u s) f (u i && !s) ?_ _ (RowSynthesisDiagonal.accept_entry P c (o.getD y))
  intro x
  have test := Request.reads suite.projectionMachine false (enableVote p j w c n k i)
    (atWire p j (selector w c.bits n k 0))
    (RowSynthesisPacket.projection c (goal p j w c n k o) (span p j (row w c.bits n k))
      (span p j (serial w c.bits n k)) (output S))
    (coinData S c n k y u s x) (b := f x) (by
      rw [RowSynthesisPacket.projection_eq _ _ _ _ _ _ (o.getD y) x.2.1 x.2.2
        (target_ready S c n k o y u s x) (by rw [coinData,span_eq,row_ready])
        (by rw [coinData,span_eq,serial_ready]),coinData,output_eq]
      exact suite.projection_ok _ _ _ _ _ _)
  rw [fires S c n k y u s x i,chooses S c n k y u s x] at test
  cases s <;> exact test

include room in
theorem clear (y : Y) (i : Fin n) (u : Bits n) (s : Bool) :
    let E := place (coinPanel S c n k pad y u s)
    Moves ((clearLabel p j w c n k (enableVote p j w c n k i)).word pad) E E
      (choice (reflect (blank (Fin D) ((label w c).symm (zero _)))) (u i && s)) := by
  refine RowSynthesisZero.control (label w c) (coinData S c n k y u s) true
    (enableVote p j w c n k i) (atWire p j (selector w c.bits n k 0))
    (span p j (active w c.bits n k)) (room.label _) (u i && s) ?_ ?_
  · intro x
    rw [coinData,span_eq,ready,active_at]
  · intro x
    rw [fires,chooses]
    cases s <;> rfl

include room in
theorem selector_clear (y : Y) (i : Fin n) (u : Bits n) :
    let E := place (live S c n k pad y () u)
    Moves ((clearChoice p j w c n k (enableVote p j w c n k i)).word pad) E E
      (choice (reflect (blank (Fin D × L) (bit.symm (zero _)))) (u i)) := by
  refine RowSynthesisZero.control bit (fun x : A₂ => coinData S c n k y u x.2 x.1) false
    (enableVote p j w c n k i) (Sum.inl false)
    (span p j (selector w c.bits n k)) (room.choice _) (u i) ?_ ?_
  · intro x
    rw [coinData,span_eq]
    apply congrArg (fun v : Bits 1 => List.ofFn v)
    funext j
    rw [Subsingleton.elim j 0]
    exact selector_at ..
  · intro x
    rw [fires]
    cases u i <;> rfl

include room in
theorem tally (y : Y) :
    let E := place (answer S c n k pad y)
    Moves ((ballot p j w c n k).word pad) E E (mark (A₂) (@vote n)) := by
  let e := fun x : (A₂ × Bits n) × Unit => coinData S c n k y x.1.2 x.1.1.2 x.1.1.1
  refine Request.phase_action _ room.ballot e (fun x => vote x.1.2 x.2) ?_ _
    (by intro a b; rw [RowSynthesisDiagonal.mark_entry]; split_ifs <;> rfl)
  intro x
  dsimp only [ballot,e,coinData]
  rw [span_eq,ready,votes_at]
  exact suite.vote_ok _ _

end
end OwfCommit.RowSynthesisBallot
