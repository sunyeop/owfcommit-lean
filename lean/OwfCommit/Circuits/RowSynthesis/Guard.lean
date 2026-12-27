import OwfCommit.Circuits.RowSynthesis.Domain
import OwfCommit.Circuits.RowSynthesis.Answer

/-! The response preserves valid workspace encodings on every old
scratch state. Every projected bit field, including the padded coin,
admits a sign-machine evaluation. -/
namespace OwfCommit.RowSynthesisGuard

open Matrix SimulatorCost VerifierInputWalk
open HeavyParentInstrument RowSynthesisField RowSynthesisFrames
open RowSynthesisLenses RowSynthesisCoin RowSynthesisRequest RowSynthesisAnswer
open RowSynthesisCalls
open RowSynthesisDomain (valid call around_keeps step_keeps empty)
open RowSynthesisPacket (Packet values field)
open RowSynthesisSupport (Keeps)
open RowSynthesisLabels (ticket)
open PhaseProbeLoad (Address)
open PhaseProbeEndpoint (suite)
open RowOperatorSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] PhaseProbeUniform.SignMachine.Reads

theorem evaluates {d a : ℕ} (on : Bool) (l b : Address d) (f : Fin a → Fin d)
    (x : Bits d) :
    let R := RowSynthesisZero.call on l b (field f)
    ∃ z, R.signer.Reads (values R.input x) z := by
  refine ⟨_,Request.reads suite.zeroMachine on l b (field f) x (b := PhaseProbeZero.sign (x ∘ f)) ?_⟩
  rw [RowSynthesisPacket.values_field]
  exact suite.zero_ok _ _

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "Y" => Bits (w+1)
local notation "T" => total w c.bits n k
local notation "V" => valid S T pad
local notation "W" => p+j+T+2

theorem projection (o : Option Y) (l : Address W) (x : Bits W) :
    let R := check S c n k o l
    ∃ z, R.signer.Reads (values R.input x) z := by
  let y := o.getD (x ∘ wire p j ∘ target w c.bits n k)
  let h := x ∘ wire p j ∘ row w c.bits n k
  let t := (ticket c).symm (x ∘ wire p j ∘ serial w c.bits n k)
  let b := PhaseProbeLoad.read (output S) x
  refine ⟨_,Request.reads suite.projectionMachine false l (atWire p j (selector w c.bits n k 0))
    (RowSynthesisPacket.projection c (goal p j w c n k o) (span p j (row w c.bits n k))
      (span p j (serial w c.bits n k)) (output S)) x
       (b := PhaseProbePredicate.reject c y h t b) ?_⟩
  have get : values (goal p j w c n k o) x = List.ofFn y := by
    unfold y
    cases o with
    | some _ => exact RowSynthesisPacket.values_literal _ _
    | none => exact RowSynthesisPacket.values_field _ _
  rw [RowSynthesisPacket.projection_eq c _ (span p j (row w c.bits n k)) (span p j (serial w c.bits n k)) (output S) x y h t get
    (RowSynthesisPacket.values_field _ _)
    (by rw [span,RowSynthesisPacket.values_field]; unfold t; rw [Equiv.apply_symm_apply])]
  exact suite.projection_ok _ _ _ _ _ _

variable (room : Enough S c n k pad)
include room in
theorem clear_label (i : Fin n) : Keeps V (reflectLabel p j w c n k pad i) := by
  refine around_keeps (RowSynthesisDomain.mix S pad (active w c.bits n k)).reverse ?_
  refine call S pad _ (room.label (enableVote p j w c n k i)) ?_
  exact evaluates _ _ _ _

include room in
theorem clear_choice (i : Fin n) : Keeps V (reflectChoice p j w c n k pad i) := by
  refine around_keeps (RowSynthesisDomain.mix S pad (selector w c.bits n k)).reverse ?_
  refine call S pad _ (room.choice (enableVote p j w c n k i)) ?_
  exact evaluates _ _ _ _

include room in
theorem controlled (o : Option Y) (i : Fin n) :
    Keeps V (RowSynthesisAnswer.controlled S c n k pad o i) :=
  (call S pad _ (room.projection o (enableVote p j w c n k i))
    (projection S c n k o (enableVote p j w c n k i))).append
    (around_keeps (RowSynthesisDomain.row S pad (row w c.bits n k)).reverse
      (clear_label S c n k pad room i))

include room in
theorem whole (o : Option Y) : Keeps V (program S c n k pad o).word := by
  have prep : Keeps V (seed S c n k pad) :=
    (RowSynthesisDomain.mix S pad (active w c.bits n k)).append
      (RowSynthesisDomain.row S pad (row w c.bits n k))
  have walk : Keeps V (filter S c n k pad o).forward := by
    refine ((RowSynthesisDomain.mix S pad (selector w c.bits n k)).append
      (RowSynthesisStable.chain (f := (filter S c n k pad o).test) ?_)).append (empty _)
    intro i
    exact step_keeps (RowSynthesisDomain.h S pad (votes w c.bits n k i))
      (controlled S c n k pad room o i) (clear_choice S c n k pad room i)
  refine prep.append (around_keeps walk (call S pad _ room.ballot ?_))
  intro x
  dsimp only [ballot,span]
  rw [RowSynthesisPacket.values_field]
  exact ⟨_,suite.vote_ok _ _⟩

end
end OwfCommit.RowSynthesisGuard
