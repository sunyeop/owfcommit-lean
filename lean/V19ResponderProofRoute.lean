import V19ResponderProofDriver

/-! Public clock tests and routing consume only the projected recording data. -/
namespace OwfCommit.V19ResponderProofRoute

open ClassicalInteraction V19FlowProofPlan V19ResponderProofLocal
open V19ResponderProofLink
open V19ResponderProofEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening V19PrivateStopping
open V19HeavyParentInstrument V19PropagateProof V19UniformCollision
open TwoPhaseCommitment (Schedule)
open V19KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofDriver
open V19BranchExecution V19FirstHitContinuation
open private OwfCommit.V19UniformCollision.replyTo OwfCommit.V19UniformCollision.routeStep
  OwfCommit.V19UniformCollision.arrivalRoute OwfCommit.V19UniformCollision.maskCode
  OwfCommit.V19UniformCollision.stepCode OwfCommit.V19UniformCollision.nativeStep from V19UniformCollision

variable {C : Circuit} {M : Type} {d k : ℕ}
    (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

abbrev Select (M : Type) := Fin (A.copies.count n) → Transcript → Message → M → Bool

variable (choose : Select A n M) (active : Active A n) (tape : Tape A n)

def reply (t : Transcript) (e : Emitted C M) : Option (Record C M) :=
  let t' := t ++ [(e.1,wire A n R tape t e.1)]
  if R.valid n t' then some (t',e.2) else none

def allowed (j : ℕ) (t : Transcript) (e : Emitted C M) : Bool :=
  match scheduled A n j with
  | none => true
  | some i => if active i then
      match wire A n R tape t e.1 with
      | [b] => b != choose i t e.1 e.2.2
      | _ => false
    else true

def earlier (j : ℕ) (t : Transcript) : Option (Emitted C M) → Option (Record C M)
  | none => none
  | some e => if allowed A n R choose active tape j t e then reply A n R tape t e else none

def wanted (i : Fin (A.copies.count n)) (t : Transcript) (e : Emitted C M) : Bool :=
  if active i then
    match wire A n R tape t e.1 with
    | [b] => decide (b = choose i t e.1 e.2.2)
    | _ => false
  else false

def arriving (i : Fin (A.copies.count n)) (t : Transcript) :
    Option (Emitted C M) → Option (Record C M)
  | none => none
  | some e => if wanted A n R choose active tape i t e then reply A n R tape t e else none

variable (D : Recording C) (project : D.Memory → M)

def select : Predicate D A n := fun i t m x => choose i t m (project x)

theorem reply_eq (t : Transcript) (e : Packet D) :
    reply A n R tape t (packet D project e) =
      (OwfCommit.V19UniformCollision.replyTo D A n R tape t e).map (row D project) := by
  unfold reply packet OwfCommit.V19UniformCollision.replyTo
  dsimp only
  split <;> rfl

theorem earlier_eq (j : ℕ) (x : RowLabel D) (e : Packet D) :
    earlier A n R choose active tape j x.transcript (some (packet D project e)) =
      (OwfCommit.V19UniformCollision.routeStep D A n R (select A n choose D project)
        active tape j x (some e)).map (row D project) := by
  rw [earlier,reply_eq]
  change (if allowed A n R choose active tape j x.transcript (packet D project e) then
    _ else none) = Option.map _ (if allowed A n R choose active tape j x.transcript
      (packet D project e) then
        OwfCommit.V19UniformCollision.replyTo D A n R tape x.transcript e else none)
  split <;> rfl

theorem arriving_eq (i : Fin (A.copies.count n)) (x : RowLabel D) (e : Packet D) :
    arriving A n R choose active tape i x.transcript (some (packet D project e)) =
      (OwfCommit.V19UniformCollision.arrivalRoute D A n R (select A n choose D project)
        active tape i x (some e)).map (row D project) := by
  rw [arriving,reply_eq,OwfCommit.V19UniformCollision.arrivalRoute]
  simp only [wanted,packet,select]
  cases active i with
  | false => rfl
  | true =>
    cases wire A n R tape x.transcript e.digest with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | cons => rfl
      | nil =>
        by_cases h : b = choose i x.transcript e.digest (project e.memory) <;> simp [h]

theorem native_eq (x : RowLabel D) (e : Message × C.Control) :
    reply A n R tape x.transcript (e.1,e.2,project x.memory) =
      (OwfCommit.V19UniformCollision.replyTo D A n R tape x.transcript
        ⟨e.1,e.2,x.memory⟩).map (row D project) :=
  reply_eq A n R tape D project x.transcript ⟨e.1,e.2,x.memory⟩

end
end OwfCommit.V19ResponderProofRoute

