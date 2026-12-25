import V19ResponderProofSpace
import V19ResponderProofLoop

/-! A polynomial scratch bound also holds for the suffix loop on arbitrary initial records. -/
namespace OwfCommit.V19ResponderProofRange

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open V19ResponderProofData V19ResponderProofCompose
open V19ResponderProofOption (encode)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofDriver
open ClassicalInteraction NativeSenderOpening
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19RoutineProofScan (wrap project)
open GraphWire (frame)
open V19ResponderProofCodec (Codec)
open V19ResponderProofOption (byCode failed present)
set_option maxRecDepth 2400
open V19PrivateStopping (Active wire)
open TwoPhaseCommitment (Schedule)
open V19KeyInjection (Tape Rest inject)
open V19ResponderProofRoute (Select reply earlier arriving)
open V19ResponderProofRound (step native arrive mask)
open V19ResponderProofSequence (earlierSteps initial beginAt tail)
open V19ResponderProofPost (total offset later post)
open V19HonestProofTraffic (Width traceSize)
open V19PreKeyExecution (boundary)

variable {C : Circuit} {M : Type} {d k : ℕ} {P : Driver C M d k}
    {A : Schedule} {R : PublicStop.Rule} {n j b : ℕ} {a : Codec C M}
open V19ResponderProofSpace (Limits Valid capacity)
open V19ResponderProofLoop (loop atTick)
open V19BranchExecution (answerAt)
open V19RoutineProofGather (size_record)


variable (P A n R)
    (choose : Select A n M) (active : Active A n) (z : Tape A n)

theorem front (m : M) (j : ℕ) :
    earlierSteps P A n R choose active z m j =
      loop (some (initial C m)) P.block (step P A n R choose active z) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [earlierSteps,loop,ih]

theorem back (o : Option (Record C M)) (l j : ℕ) :
    V19ResponderProofSequence.tail P A n R z o l j =
      loop o P.sendTime (fun i => native P A n R z (l+i)) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [V19ResponderProofSequence.tail,loop,ih]

variable {P A n R choose active z} (H : Limits P a R n b) {o : Option (Record C M)}

include H

theorem newRow (h : List (Bits k)) (pos : ∀ y, o = some y → y.1.length ≤ j) (l : ℕ) :
    Valid a R n b (j+1) ((native P A n R z l o).output h) := by
  cases o with
  | none => exact fun _ h => nomatch h
  | some y =>
    simp only [native,V19ResponderProofLocal.map]
    cases eq : (P.send l y.1 y.2.1).output h with
    | none => exact fun _ h => nomatch h
    | some e =>
      exact V19ResponderProofSpace.answer (e := (e.1,e.2,y.2.2)) z (pos y rfl)
        (H.send _ _ _ _ e eq)

theorem laterRow (l j : ℕ) (h : List (Bits k)) :
    Valid a R n b ((encode a.state o).length+(j+1))
      ((V19ResponderProofSequence.tail P A n R z o l (j+1)).output h) := by
  induction j generalizing h with
  | zero =>
    rw [V19ResponderProofSequence.tail]
    apply newRow H
    intro y eq
    change o = some y at eq
    rw [eq]
    simp only [encode,List.length_cons,Codec.state,List.length_append,
      GraphWire.frame_length,size_record]
    omega
  | succ j ih =>
    rw [V19ResponderProofSequence.tail]
    apply newRow H
    intro y eq
    exact (ih _ y eq).2.1

theorem frontRoom (m : M) (h : List (Bits k)) {L : ℕ} (le : j ≤ L) :
    (encode a.state (atTick (some (initial C m)) P.block (step P A n R choose active z) h j)).length ≤
      capacity b L := by
  rw [atTick,← front]
  exact V19ResponderProofSpace.size H (V19ResponderProofSpace.prefixValid H choose active z m j _) le

theorem backRoom (l : ℕ) (h : List (Bits k)) {L : ℕ} (le : j ≤ L) :
    (encode a.state (atTick o P.sendTime (fun i => native P A n R z (l+i)) h j)).length ≤
      (encode a.state o).length + capacity b ((encode a.state o).length+L) := by
  rw [atTick,← back]
  cases j with
  | zero => exact Nat.le_add_right _ _
  | succ j =>
    exact (V19ResponderProofSpace.size H (laterRow H l j _)
      (Nat.add_le_add_left le _)).trans (Nat.le_add_left _ _)


end
end OwfCommit.V19ResponderProofRange

