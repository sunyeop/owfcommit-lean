import V19TargetProofFreshSteps

/-! Generate the next gate by dividing the elapsed time by the cycle duration, with a separate branch for the final estimate. -/
namespace OwfCommit.V19TargetProofFreshClock

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable
open V19HonestProofBits (width)
open V19TargetProofSchedule (Num BitCode)
open V19RecordProofCodec (cell)
open V19FairTapeMachine (append append_cells)
open V19FlowProofSpec (record)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofLocal (bind constant)
open V19FreshProofPlan (steps stopped pick)
open V19GaugeProof (Run)
open V19FreshProofRead (singleCycle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19TargetProofFreshSteps (during finalTick)

variable {X : Type} {r k d c l j : X → ℕ} {u : X → Word}
    {E A : X → Type}
    {C : ∀ x, Plan (E x × Option (A x)) (d x) (k x)}
    {L : ∀ x, Plan (E x) (d x) (k x)}
    {ec : ∀ x, E x × Option (A x) → Word} {el : ∀ x, E x → Word}
    {h : ∀ x, List (Bits (k x))}

theorem issue (H : Fits r u) (K : Num r u k) (T : Num r u c) (J : Num r u j)
    (S : Serves r u C c ec) (F : Serves r u L l el)
    (D : Slots r u h) (bound : ∀ x, (h x).length < j x*c x+l x) :
    Commands r u (fun x => gatesOf ((steps (C x) (c x) (L x) (j x)).word (h x))) := by
  have limit := times H J T
  apply branch H (natLt H D.count limit)
  · let p := fun i : {x // (h x).length < j x*c x} => i.val
    let G := (Access.same H).restrict p
    let a := fun i => (h (p i)).length / c (p i)
    have pos (i) : 0 < c (p i) := Nat.pos_of_mul_pos_left
      ((Nat.zero_le (h (p i)).length).trans_lt i.property)
    have lo (i) : a i*c (p i) ≤ (h (p i)).length := Nat.div_mul_le_self _ _
    have hi (i) : (h (p i)).length < (a i+1)*c (p i) :=
      (Nat.div_lt_iff_lt_mul (pos i)).mp (Nat.lt_succ_self _)
    have inside (i) : a i < j (p i) := (Nat.div_lt_iff_lt_mul (pos i)).mpr i.property
    have period := T.restrict p
    have I := V19RoutineProofSum.floor G.fit (D.restrict p).count period
    have tail := ((D.restrict p).split G.fit (K.restrict p) (times G.fit I period) lo).2
    have e (i) : ((h (p i)).drop (a i*c (p i))).length < c (p i) := by
      rw [List.length_drop]
      have hi' := hi i
      rw [Nat.succ_mul] at hi'
      have lo' := lo i
      omega
    apply (S.command p _ G tail e).output
    intro i
    exact congrArg (fun w => V19RoutineProofSequence.serial V19GateStream.encodeStep
      (gatesOf (d := d (p i)) w))
      (during (C (p i)) _ (L (p i)) _ _ _ (inside i) (lo i) (hi i)).symm
  · let p := fun i : {x // ¬ (h x).length < j x*c x} => i.val
    let G := (Access.same H).restrict p
    have lo (i) : j (p i)*c (p i) ≤ (h (p i)).length := Nat.le_of_not_lt i.property
    have tail := ((D.restrict p).split G.fit (K.restrict p) (limit.restrict p) lo).2
    have e (i) : ((h (p i)).drop (j (p i)*c (p i))).length < l (p i) := by
      rw [List.length_drop]
      have hi := bound (p i)
      have lo' := lo i
      omega
    apply (F.command p _ G tail e).output
    intro i
    exact congrArg (fun w => V19RoutineProofSequence.serial V19GateStream.encodeStep
      (gatesOf (d := d (p i)) w))
      (finalTick (C (p i)) _ (L (p i)) _ _ (lo i)).symm

end
end OwfCommit.V19TargetProofFreshClock
