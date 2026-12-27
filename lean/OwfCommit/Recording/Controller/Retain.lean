import OwfCommit.Recording.Controller.Lift
import OwfCommit.Recording.Controller.Link

/-! Relate the classical table and live sender to both retained registers.
An arbitrary encoder of observables describes the inner memory. -/
namespace OwfCommit.RecorderControllerRetain

open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace HeavyWorkspaceSender
open ProverInstruments NativeSenderOpening EffectBound HeavyParentInstrument
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerLink RepairOperation
open HeavyReachableWindow RecorderControllerLift RecorderControllerAction
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d D k t : ℕ} {X Y Ω E Z C : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype E]
  (J : Instrument X d) (slots r used : ℕ) (encode : Operator D → Operator d)

local notation "L" => retainedLayout J slots r

def relation : ResponseSamplerLink.Relation (dim J slots r) D :=
  fun A B => Restricts J slots r used A (encode B)

theorem root (P : RecorderInstrument.Plan Ω E Y d) (w : ℕ) [NeZero w]
    (f : RecorderInstrument.StoppedOutcome Ω E Y w → Z) (Q : Plan Z D k)
    (ok : ∀ B : Z → Operator D, encode (eval Q t [] B) =
      ipull (P.liveStopped w) (fun z => encode (B (f z)))) :
    Match (relation J slots r used encode) (relation J slots r used encode)
      f Q t ((liftPlan J slots r P).liveStopped w) := by
  intro A B h
  unfold relation
  rw [ok]
  exact live P w h

theorem outer_send (S : Action C d)
    (Q : Plan (Option (Message × C)) D k) (zero : encode 0 = 0)
    (ok : Live (fun A B => A = encode B) (fun A B => A = encode B) id Q t (Program.send S)) :
    Live (relation J slots r used encode) (relation J slots r used encode)
      id Q t (Program.send (action L S)) := by
  intro A B ha hb h
  have hz : encode (B none) = 0 := by rw [hb,zero]
  have base : pull (Program.send S) (encode ∘ B) = encode (eval Q t [] B) :=
    ok _ _ hz hb (fun _ => rfl)
  have test (y : Option (Message × C)) : Restricts J slots r used (A y) (encode (B y)) := by
    cases y with
    | none => rw [ha,hz]; exact restrict_zero
    | some y => exact h y
  unfold relation
  rw [← base]
  exact restrict_sum fun y => lifted S.instrument y (test (S.report y))

open private OwfCommit.HeavyHistoryWorkspace.onData_adj
  OwfCommit.HeavyHistoryWorkspace.onData_mul from OwfCommit.Recording.HeavySources.HistoryWorkspace

theorem inner_send (S : Action C d)
    (Q : Plan (Option (Message × C)) D k) (zero : encode 0 = 0)
    (ok : Live (fun A B => A = encode B) (fun A B => A = encode B) id Q t (Program.send S)) :
    Live (fun A B => A = onData J slots r (encode B))
      (fun A B => A = onData J slots r (encode B)) id Q t (Program.send (action L S)) := by
  intro A B ha hb h
  have hz : encode (B none) = 0 := by rw [hb,zero]
  have base : pull (Program.send S) (encode ∘ B) = encode (eval Q t [] B) :=
    ok _ _ hz hb (fun _ => rfl)
  have test (y : Option (Message × C)) : A y = onData J slots r (encode (B y)) := by
    cases y with
    | none => rw [ha,hz,map_zero]
    | some y => exact h y
  rw [← base]
  change (∑ y, ∑ i, (onData J slots r (S.instrument.kraus y i))ᴴ *
      A (S.report y) * onData J slots r (S.instrument.kraus y i)) =
    onData J slots r (∑ y, ∑ i, (S.instrument.kraus y i)ᴴ *
      encode (B (S.report y)) * S.instrument.kraus y i)
  simp only [test,← OwfCommit.HeavyHistoryWorkspace.onData_adj,
    ← OwfCommit.HeavyHistoryWorkspace.onData_mul,map_sum]

theorem send {X' : Type} [Fintype X'] (J' : Instrument X' (dim J slots r))
    (s r' : ℕ) (S : Action C d)
    (Q : Plan (Option (Message × C)) d k)
    (ok : Live (fun A B => A = B) (fun A B => A = B) id Q t (Program.send S)) :
    Live (relation J' s r' used (onData J slots r))
      (relation J' s r' used (onData J slots r)) id Q t
      (Program.send (action (retainedLayout J' s r') (action L S))) :=
  outer_send J' s r' used (onData J slots r) _ Q (map_zero _)
    (inner_send J slots r id S Q rfl ok)

end
end OwfCommit.RecorderControllerRetain
