import V19ResponderProofChain
import V19ResponderProofClock

/-! The classical controller computes all three parts of one recorded send. -/
namespace OwfCommit.V19ResponderProofEmit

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
open V19ResponderProofClock (Clock)
open V19ResponderProofChain (chain branchMap)

variable {X : Type} {r n d k j : X → ℕ} {u : X → Word}
    {C : X → Circuit} {M : X → Type} {a : ∀ x, Codec (C x) (M x)}
    {P : ∀ x, Driver (C x) (M x) (d x) (k x)}
    {y : ∀ x, Record (C x) (M x)}
    (A : Clock r u P a n) (fit : Fits r u) (lt : ∀ x, j x < n x)
    (J : Computes r u (digits j)) (Y : Computes r u (fun x => (a x).state (y x)))
include A fit lt J Y


theorem captureSend :
    Serves r u (fun x => before (P x) (j x) (y x))
      (fun x => (P x).captureTime + (P x).sendTime) (fun x => encode (a x).out) := by
  obtain ⟨T,B,L⟩ := V19ResponderProofCodec.state (a := a) (y := y) fit Y
  have pre := A.capture id j _ _ _ (Access.same fit) lt J T B L
  have send := A.send id j _ _ (Access.same fit) lt J T B
  unfold before
  apply chain _ pre A.width A.captureTime
  · exact failed fit
  intro Z s v p m H M
  dsimp only
  apply V19ResponderProofChain.lift (fun z e => (e.1,e.2,m z)) H.fit (send.pull H)
  intro U q w g o G E
  have pack := V19ResponderProofCodec.sent (a := fun i => a (p (g i))) (p := o) G.fit E
  exact V19ResponderProofCodec.pack (a := fun i => a (p (g i)))
    (e := fun i => ((o i).1,(o i).2,m (g i))) G.fit pack.1 pack.2 (G.get M)

theorem all :
    Serves r u (fun x => emit (P x) (j x) (y x))
      (fun x => (P x).block) (fun x => encode (a x).out) := by
  have first := captureSend (y := y) A fit lt J Y
  have T := (V19ResponderProofCodec.state (a := a) (y := y) fit Y).1
  unfold emit Driver.block
  apply chain _ first A.width (plus fit A.captureTime A.sendTime)
  · exact failed fit
  intro Z s v p e H E
  obtain ⟨B,C,L⟩ := V19ResponderProofCodec.unpack (a := fun z => a (p z)) (e := e) H.fit E
  have after := A.post p _ _ _ _ _ H (fun i => lt (p i)) (H.get J) (H.get T) B C L
  dsimp only
  apply V19ResponderProofChain.lift (fun z m => ((e z).1,(e z).2.1,m)) H.fit after
  intro U q w g o G O
  exact V19ResponderProofCodec.pack (a := fun i => a (p (g i)))
    (e := fun i => ((e (g i)).1,(e (g i)).2.1,o i)) G.fit (G.get B) (G.get C) O


end
end OwfCommit.V19ResponderProofEmit

